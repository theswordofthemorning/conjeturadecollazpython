"""Cubre todos los destinos con dos impares adicionales.

La columna desprovista de arcos en la fecha anterior se comprueba
directamente mediante las dos potencias, sin el algoritmo de barrido.
Con --certificado K se emite la prueba de cobertura en Lean para K=17,18.
"""
import argparse
import csv
import sys


def exige(h, motivo):
    if not h:
        raise ArithmeticError(motivo)


def inicios(k, limite):
    """El arco de diferencia g comienza en la potencia congruente a 3+2^g."""
    m = 3**(k+2)
    ajustes = []
    for j in range(1,k+2):
        periodo = 2*3**(j-1)
        s = pow(2,-periodo,m)
        ajustes.append((3**j,periodo,(1,s,s*s%m)))
    z = 1
    for g in range(1,limite):
        z = z*2%m
        a = (3+z)%m
        e = int(a%3 == 2)
        if e:
            a = a*((m+1)//2)%m
        for b,v,f in ajustes:
            u = a//b%3
            if u:
                e += v*u
                a = a*f[u]%m
        exige(pow(2,e,m) == (3+z)%m, "Inicio incorrecto")
        yield (e,g)


def minimo(k, arcos):
    largo = 2*3**(k+1)
    # Antes del inicio e, la recta que exige menos plazo tiene esta ordenada.
    anterior = min(g+largo-e for e,g in arcos)
    optimo, hueco = 0,-1
    for e,g in arcos:
        if e+anterior > optimo:
            optimo,hueco = e+anterior,e-1
        anterior = min(anterior,g-e)
    if largo+anterior > optimo:
        optimo,hueco = largo+anterior,largo-1
    return optimo,hueco


def cubre(k, d, arcos):
    """Elige un subconjunto pequeño y verifica cada congruencia de nuevo."""
    largo = 2*3**(k+1)
    m = 3**(k+2)
    inicio = 0
    mejor, base, salto = min((g+largo-e,e-largo,g) for e,g in arcos)
    indice = 0
    while inicio < largo:
        while indice < len(arcos) and arcos[indice][0] <= inicio:
            a,h = arcos[indice]
            if h-a < mejor:
                mejor,base,salto = h-a,a,h
            indice += 1
        i = inicio-base
        j = i+salto
        exige(0 <= i < j < d, "Se encontró un hueco")
        exige((3*pow(2,i,m)+pow(2,j,m))%m == pow(2,inicio,m), "Arco mal situado")
        yield i,j
        inicio += d-j


def testigo(k,d,hueco):
    """El término c falta con i<j<d-1. En d aparece con j=d-1."""
    m = 3**(k+2)
    c = pow(2,hueco,m)
    entradas = {}
    v = 1
    for j in range(d):
        i = entradas.get((c-v)%m)
        if i is not None:
            exige(j == d-1, "El supuesto hueco ya se había llenado")
            return c,i,j
        entradas.setdefault((3*v)%m,j)
        v = v*2%m
    raise ArithmeticError("El hueco final persiste")


def fila(k):
    largo = 2*3**(k+1)
    corte = min(largo+2, 8*(1 << (largo.bit_length()//2))+5)
    while True:
        arcos = sorted(inicios(k,corte))
        d,hueco = minimo(k,arcos)
        if d <= corte:
            break
        corte *= 2
    pares = list(cubre(k,d,arcos))
    c,i,j = testigo(k,d,hueco)
    return (k,3**(k+2),largo,d,len(pares),hueco,c,i,j)


def lean(k, tamano=128):
    d = {17:238897,18:238961}[k]
    largo = 2*3**(k+1)
    pares = list(cubre(k,d,sorted(inicios(k,d))))
    print("import CodexBArco\n")
    print("/- Codex B · Certificado positivo reproducible por CodexBArcos.py.")
    print(f"   {len(pares)} arcos, cada uno comprobado por el núcleo de Lean. -/")
    print("namespace CodexBArcos" + str(k))
    print("open CodexBArco CodexBCubreReloj\nset_option maxHeartbeats 0\n")
    prueba = []
    a = 0
    for i in range(0,len(pares),tamano):
        p = pares[i:i+tamano]
        b = min(largo,a+sum(d-j for _,j in p))
        nombre = "parte" + str(i//tamano)
        print(f"theorem {nombre} : CubreEntre {k} {d} {a} {b} := by")
        print("  apply tramo (s:=[")
        for j in range(0,len(p),6):
            s = ",".join(f"({v},{w})" for v,w in p[j:j+6])
            print("    " + s + ("," if j+6<len(p) else "])"))
        print("  decide +kernel\n")
        prueba.append(nombre)
        a = b
    exige(a == largo,"Falta el cierre")
    while len(prueba)>1:
        l = [f"(une {p} {q})" for p,q in zip(prueba[::2],prueba[1::2])]
        if len(prueba)%2:
            l.append(prueba[-1])
        prueba = l
    print(f"theorem cubre : Cubre {k} {d} 2 :=")
    print("  todo " + prueba[0] + "\n")
    print("end CodexBArcos" + str(k))
    print(f"\n#print axioms CodexBArcos{k}.cubre")


def parcial_ausente():
    """Con dos puntos por recta se determinan las 1458 rectas necesarias."""
    m, h, p, B = 3**14,93494368,1458,2*3**13
    def indice(a):
        e = int(a%3 == 2)
        a = (a*pow(2,-e,m))%m
        for j in range(1,14):
            v = 2*3**(j-1)*(a//(3**j)%3)
            a = a*pow(2,-v,m)%m
            e += v
        exige(a == 1 and e < B,"Error de posición")
        return e
    for i in range(p):
        x = indice((h-3*pow(2,i,m))%m)
        y = indice((h-3*pow(2,i+p,m))%m)
        t = (y-x)%B
        exige(t%p == 0,"El salto debe ser múltiplo del periodo corto")
        yield x,t//p


def ausente():
    pares = list(parcial_ausente())
    print("import CodexBLineaDieciocho\n")
    print("/- Codex B · Certificado del hueco al plazo anterior.")
    print("   Se reproduce con CodexBArcos.py --hueco. -/")
    print("namespace CodexBHuecoDieciocho")
    print("open CodexBLineaDieciocho CodexBDosPosiciones CodexBCubreReloj")
    print("set_option maxHeartbeats 0\n")
    tramos = []
    paso = 24
    for i in range(0,len(pares),paso):
        lista = pares[i:i+paso]
        nombre = "parte" + str(i//paso)
        print(f"theorem {nombre} : Entre {i} {i+len(lista)} := by")
        print("  exact tramo (s:=[")
        for j in range(0,len(lista),6):
            s = ",".join(f"({v},{w})" for v,w in lista[j:j+6])
            print("    " + s + ("," if j+6<len(lista) else "]) (by decide +kernel)"))
        print()
        tramos.append(nombre)
    while len(tramos)>1:
        l = [f"(une {p} {q})" for p,q in zip(tramos[::2],tramos[1::2])]
        if len(tramos)%2:
            l.append(tramos[-1])
        tramos = l
    print("theorem falta : ¬Acierta 18 238960 93494368 :=")
    print("  completo " + tramos[0])
    print("\ntheorem anterior : ¬Cubre 18 238960 2 := omite (by decide) falta")
    print("\nend CodexBHuecoDieciocho")
    print("\n#print axioms CodexBHuecoDieciocho.anterior")


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--certificado", choices=(17,18),type=int)
    p.add_argument("--hueco", action="store_true")
    a = p.parse_args()
    if a.hueco:
        ausente()
        return
    if a.certificado:
        lean(a.certificado)
        return
    w = csv.writer(sys.stdout,lineterminator="\n")
    w.writerow(["k","modulo","longitud_ciclo","plazo_fijo_dos_impares","arcos",
                "exponente_hueco","correccion_ausente","primer_impar","segundo_impar"])
    for k in range(19):
        w.writerow(fila(k))


if __name__ == "__main__":
    principal()

