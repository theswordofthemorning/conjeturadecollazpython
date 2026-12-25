"""Maquetar las fichas de la edición de Navidad."""
import csv
import json
from pathlib import Path

ruta = Path(__file__).resolve().parent
fase = ruta.parents[1] / "depuracion/fase4_20261218"


def tabla(nombre):
    with (ruta / nombre).open(encoding="utf8") as datos:
        return list(csv.DictReader(datos, delimiter="\t"))


def texto(s):
    return "".join(r'\char"' + format(ord(c), "04X") + "{}" if c in "#%\\&^_{}$~" else c for c in str(s))


def enlaces(cadena):
    return " · ".join("Sesión de Navidad" if r == "sesion" else "[" + r.split("/")[-1] + "](../../" + r + ")"
                      for r in cadena.split(","))


ideas = tabla("ideas.tsv")
muros = tabla("muros.tsv")
fichas = json.loads((fase/"fichas.json").read_text(encoding="utf8"))
anexo = r"""
\font\documental="[DejaVuSans.ttf]" at 9.6pt
\font\titulodoc="[DejaVuSans-Bold.ttf]" at 11.1pt
\parte{archivoes}{IX   Las preguntas de Omar}
\inicio{archivo}{IX   /   Archivo de Navidad}{De quién fue la pregunta}
La historia de este laboratorio se puede leer siguiendo una pregunta cada vez. Las páginas que vienen reúnen las propuestas, intuiciones, peticiones de control, documentos aportados y decisiones de dirección que pudimos atribuir a Omar. Cada entrada describe la idea, el resultado que se obtuvo con ella y el punto en que quedó.

Las sesenta entradas son paráfrasis de alcance desigual. Algunas guardan una pregunta nacida en conversación, otras una propuesta elaborada entre varias personas. La atribución de una iniciativa no implica la autoría exclusiva de todas las pruebas posteriores. Las fechas indican la documentación disponible. En esta copia faltaba el archivo literal de respuestas. Por eso el inventario no pretende agotar las conversaciones privadas.

\corte{Cómo seguir los documentos}
\ver{archivoideas}{O01--O60. Las ideas una a una}\par
\ver{muros}{M01--M28. Los episodios del recorrido}\par
\ver{catalogo}{H001--H119. Las fichas de los tres primeros períodos}

Los códigos O y M se encuentran también en \codigo{ideas.tsv} y \codigo{muros.tsv}, con sus referencias por archivo y línea. La guía \codigo{Ideas\_de\_Omar.md} conserva los enlaces. Las fichas H reproducen el orden y el estado documental de \codigo{fichas.json} al entrar en fase 4. Los niveles corresponden a la escala de abstracción del laboratorio.

\corte{Para volver al relato}
\ver{julio}{Las primeras preguntas de julio}\par
\ver{gao}{El texto original de Gao}\par
\ver{quince}{Las quince familias}\par
\ver{cruce}{La mesa de los quince métodos}\par
\ver{umbral}{La repetición y el primer pendiente}

\pie{Navidad de 2026. Archivo de la investigación de Omar Javier Said Duran.}
"""
md = ["# Las ideas de Omar", "Inventario de propuestas y preguntas. Las entradas son paráfrasis."]
for grupo, datos, n, clave, titulo, campos in [
    ("IX", ideas, 3, "archivoideas", "Las ideas de Omar", [("Propuesta","propuesta"),("Resultado","resultado"),("Alcance","limite")]),
    ("X", muros, 4, "muros", "Dónde se detuvo cada intento", [("Resultado","resultado"),("Límite","limite")]),
    ("XI", fichas, 5, "catalogo", "El inventario del laboratorio", [("Resultado","resultado"),("Condiciones","hipotesis")])]:
    if grupo != "IX":
        anexo += "\\parte{sec"+grupo+"}{"+grupo+"   "+titulo+"}\n"
    for i in range(0,len(datos),n):
        a = clave + (str(i) if i else "")
        anexo += "\\inicio{"+a+"}{"+grupo+"   /   "+str(i+1)+"--"+str(min(len(datos),i+n))+"}{"+titulo+"}\n"
        anexo += "\\begingroup\\raggedright\\setlength\\parskip{3pt}\\fontsize{10}{13}\\selectfont\n"
        for j,d in enumerate(datos[i:i+n]):
            if j:
                anexo += "\\par\\vfill\\medskip{\\color{raya}\\hrule}\\medskip\n"
            c = d.get("clave","H%03d"%(i+j+1))
            t = d.get("titulo",d.get("metodo"))
            if grupo == "IX":
                dato = d["fecha"]+"  ·  "+d["aporte"]
            elif grupo == "X":
                dato = d["fecha"]+"  ·  Métodos "+d["metodos"]
            else:
                dato = "Fase %s  ·  Nivel %s  ·  %s"%(d["fase"],d["nivel"],d["estado"])
            anexo += "\\par\\hypertarget{"+c+"}{}{\\sffamily\\bfseries\\color{granada}"+c+"}\\enspace{\\titulodoc "+texto(t)+"}\\par{\\color{humo}\\documental "+texto(dato)+"\\par}\n"
            md.extend(["## "+c+" · "+t,dato])
            for etiqueta,k in campos:
                anexo += "\\par{\\sffamily\\small\\bfseries\\color{pino}"+etiqueta+"}\\enspace{\\documental "+texto(d[k])+"\\par}\n"
                md.append("**"+etiqueta+"**  \n"+d[k])
            for k in ("atribucion","evidencia","fuente"):
                if k in d:
                    md.append("**"+k.capitalize()+"**  \n"+enlaces(d[k]))
        anexo += "\\par\\endgroup\\pie{\\salto{archivo}{Aportes de Omar}\\hfill\\salto{muros}{Episodios}\\hfill\\salto{catalogo}{Inventario}\\hfill\\salto{fuenteslab}{Fuentes}}\n"
(ruta/"anexo.tex").write_text(anexo, encoding="utf8")
(ruta/"Ideas_de_Omar.md").write_text("\n\n".join(md)+"\n",encoding="utf8")
