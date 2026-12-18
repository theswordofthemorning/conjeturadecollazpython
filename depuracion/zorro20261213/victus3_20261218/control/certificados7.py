"""Extrae del censo sólo los datos que necesita verificar el núcleo de Lean."""
from argparse import ArgumentParser
from pathlib import Path
import csv


def listas(fuente,nombre,tipo,verbo,casos,salida):
    lineas=[]
    with fuente.open() as f:
        for campos in csv.reader(f):
            if tipo=="Ficha":
                a,w,y,g,d,b,m,_=map(int,campos)
                v=(a,w,y,g,max(d,0),max(-d,0),b,m)
            else:
                g,d,h,x=map(int,campos)
                v=(g,max(d,0),max(-d,0),h,x)
            assert min(v)>=0
            lineas.append(v)
    assert len(lineas)==casos and len(set(lineas))==len(lineas)
    trozos=[]
    for k in range(0,len(lineas),128):
        etiqueta=nombre+str(k)
        trozos.append(etiqueta)
        salida.write(f"def {etiqueta} : List {tipo} := [\n  ")
        salida.write(",\n  ".join(map(str,lineas[k:k+128])))
        salida.write("]\n\n")
        salida.write(f"theorem {etiqueta}_ok : {etiqueta}.all {verbo}=true := by decide +kernel\n\n")
    salida.write(f"def {nombre} : List {tipo} := "+" ++ ".join(trozos)+"\n")
    salida.write(f"theorem {nombre}_ok : {nombre}.all {verbo}=true := by\n")
    salida.write(f"  unfold {nombre}\n  simp only [List.all_append, Bool.true_and, ")
    salida.write(", ".join(t+"_ok" for t in trozos))
    salida.write("]\n\n")
    salida.write(f"#print axioms {nombre}_ok\n\n")


def ejecutar(transferencias,prefijos,destino):
    with destino.open("w") as s:
        s.write("import TrasladoSiete\nnamespace CertificadosSiete\nopen TrasladoSiete\n")
        s.write("set_option maxHeartbeats 8000000\nset_option maxRecDepth 18000\n\n")
        listas(transferencias,"fichas","Ficha","certificar",4175,s)
        listas(prefijos,"prefijos","Patron","verificar",728,s)
        s.write("end CertificadosSiete\n")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Activar los controles")
    p=ArgumentParser()
    for nombre in ("transferencias","prefijos","destino"):
        p.add_argument("--"+nombre,type=Path,required=True)
    ejecutar(**vars(p.parse_args()))
