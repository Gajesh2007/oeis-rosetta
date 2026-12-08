PYTHON   := $(if $(wildcard .venv/bin/python),.venv/bin/python,python3)
TECTONIC := $(shell command -v tectonic 2>/dev/null)
LATEX    := pdflatex
BIBTEX   := bibtex
MAIN     := paper

.PHONY: all pdf lean verify figures clean

all: lean verify figures pdf

pdf: $(MAIN).tex references.bib sections/*.tex figures/*.pdf
	@if [ -n "$(TECTONIC)" ]; then \
		$(TECTONIC) $(MAIN).tex; \
	elif command -v $(LATEX) >/dev/null 2>&1; then \
		$(LATEX) -interaction=nonstopmode -halt-on-error $(MAIN).tex && \
		$(BIBTEX) $(MAIN) && \
		$(LATEX) -interaction=nonstopmode -halt-on-error $(MAIN).tex && \
		$(LATEX) -interaction=nonstopmode -halt-on-error $(MAIN).tex; \
	else \
		echo "Error: neither tectonic nor $(LATEX) found. Install Tectonic or TeX Live / MacTeX."; \
		exit 1; \
	fi

lean:
	cd lean && lake build

verify:
	$(PYTHON) verification/verify_all_theorems.py
	$(PYTHON) verification/check_hayes_a005756.py

figures:
	$(PYTHON) verification/generate_figures.py

clean:
	rm -f $(MAIN).aux $(MAIN).bbl $(MAIN).blg $(MAIN).log $(MAIN).out \
	      $(MAIN).toc $(MAIN).fls $(MAIN).fdb_latexmk $(MAIN).synctex.gz \
	      $(MAIN).pdf sections/*.aux
