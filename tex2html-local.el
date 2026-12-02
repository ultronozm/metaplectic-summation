;;; tex2html-local.el --- Site HTML postprocessing  -*- lexical-binding: t; -*-

;;; Commentary:

;; Site-specific additions to the tex-site converter, loaded through
;; config.json (build.elisp).  They run on
;; `tex2html-postprocess-html-functions', after the engine has resolved
;; references, numbers, citations and the table of contents.
;;
;; - Unlabeled theorem-like environments continue their counter within
;;   the section, instead of pandoc's running count.
;; - A citation of several keys links to the entry of its first key.
;; - Code in table cells may break after dots and underscores.
;;; Code:

(require 'cl-lib)
(require 'sgml-mode)
(require 'subr-x)
(require 'xml)

(defvar tex2html-theorem-names)
(declare-function tex2html-label-number-hash-table "tex2html")

(defun tex2html-local--div-end (beg)
  "Return the end of the element starting at BEG."
  (save-excursion
    (goto-char beg)
    (sgml-skip-tag-forward 1)
    (point)))

(defun tex2html-local--shared-counters (texfile)
  "Map each environment of TEXFILE declared as \\newtheorem{ENV}[COUNTER]
to COUNTER, in a hash table."
  (let ((map (make-hash-table :test 'equal)))
    (when (file-exists-p texfile)
      (with-temp-buffer
        (insert-file-contents texfile)
        (goto-char (point-min))
        (while (re-search-forward
                "\\\\newtheorem\\*?{\\([^}]+\\)}\\[\\([^]]+\\)\\]" nil t)
          (puthash (match-string 1) (match-string 2) map))))
    map))

(defun tex2html-local-fix-theorem-numbers (auxfile)
  "Number theorem-like divs as LaTeX does, using AUXFILE.
Labelled environments take their number from the aux file.  Unlabelled
ones continue the count of their counter within the current section, as
for \\newtheorem{problem}{Problem}[section].  Environments declared
with \\newtheorem{ENV}[COUNTER] in the note share COUNTER."
  (let ((labels (tex2html-label-number-hash-table auxfile))
        (shared (tex2html-local--shared-counters
                 (concat (file-name-sans-extension auxfile) ".tex")))
        (counters (make-hash-table :test 'equal))
        (env-re (regexp-opt tex2html-theorem-names))
        prefix)
    (goto-char (point-min))
    (while (re-search-forward
            (concat "<h1\\([^>]*\\)>\\|<div\\(?: id=\"\\([^\"]+\\)\"\\)? class=\"\\("
                    env-re "\\)\"[^>]*>")
            nil t)
      (if (match-beginning 1)
          (let ((attrs (match-string 1)))
            (unless (string-match-p "unnumbered" attrs)
              (clrhash counters)
              (setq prefix
                    (and (string-match "id=\"\\([^\"]+\\)\"" attrs)
                         (gethash (match-string 1 attrs) labels)))))
        (let* ((label (match-string 2))
               (env (gethash (match-string 3) shared (match-string 3)))
               (end (tex2html-local--div-end (match-beginning 0)))
               (number (and label (gethash label labels))))
          (if number
              (when (string-match "\\([0-9]+\\)\\'" number)
                (puthash env (string-to-number (match-string 1 number))
                         counters))
            (let ((n (1+ (gethash env counters 0))))
              (puthash env n counters)
              (setq number (if prefix (format "%s.%d" prefix n)
                             (number-to-string n)))))
          (when (re-search-forward
                 "<strong>\\([^<]*?\\) [0-9.]+</strong>" end t)
            (replace-match (concat "<strong>\\1 " number "</strong>")
                           t nil)))))))

(defun tex2html-local-fix-multi-cites (_auxfile)
  "Link each citation of several keys to the entry of its first key.
Pandoc links \\cite{A, B} to \"#ref-A B\", which is no anchor."
  (goto-char (point-min))
  (while (re-search-forward "href=\"#ref-\\([^\" ]+\\) [^\"]*\"" nil t)
    (replace-match "href=\"#ref-\\1\"" t)))

(defun tex2html-local-break-table-code (_auxfile)
  "Allow line breaks after dots and underscores in code in table cells.
Long identifiers, such as Lean declaration names, otherwise widen their
column until the table overflows the page."
  (goto-char (point-min))
  (while (re-search-forward "<td[ >]" nil t)
    (let ((end (save-excursion (search-forward "</td>" nil t))))
      (while (and end (re-search-forward "<code>\\([^<]*\\)</code>" end t))
        (let ((text (replace-regexp-in-string
                     "\\([._]\\)" "\\1<wbr>" (match-string 1))))
          (setq end (+ end (- (length text) (length (match-string 1)))))
          (replace-match (concat "<code>" text "</code>") t t))))))

(add-hook 'tex2html-postprocess-html-functions #'tex2html-local-fix-theorem-numbers)
(add-hook 'tex2html-postprocess-html-functions #'tex2html-local-break-table-code t)
(add-hook 'tex2html-postprocess-html-functions #'tex2html-local-fix-multi-cites t)

(provide 'tex2html-local)
;;; tex2html-local.el ends here
