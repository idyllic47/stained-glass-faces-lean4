PDFLATEX ?= pdflatex
FLAGS = -interaction=nonstopmode -halt-on-error

.PHONY: all clean
all: stained_glass_faces.pdf

stained_glass_faces.pdf: stained_glass_faces.tex
	$(PDFLATEX) $(FLAGS) $<
	$(PDFLATEX) $(FLAGS) $<

clean:
	$(RM) stained_glass_faces.aux stained_glass_faces.log stained_glass_faces.out stained_glass_faces.toc stained_glass_faces.fls stained_glass_faces.fdb_latexmk stained_glass_faces.synctex.gz
