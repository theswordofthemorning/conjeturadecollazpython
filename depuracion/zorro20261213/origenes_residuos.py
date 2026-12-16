"""Construcción de orígenes izquierdos y tabla afín para los plazos cortos."""
import argparse
from pathlib import Path


def precio(m, n):
    """Coste de la rama que invierte primero un par y luego n impares."""
    if n < 0 or (2*m+1) % 3**n:
        raise ValueError((m, n))
    return 16*(2**n*((2*m+1)//3**n)-1)


def directo(m, plazo):
    """Un par (x, j) con T^j(x)=m. Puede haber un origen anterior."""
    if m <= 0 or m % 3 == 0 or plazo < 0:
        raise ValueError((m, plazo))
    z, pasos = m, 0
    if m % 9 == 4:
        z, pasos = 2*m, 1
    while z % 9 == 8 and pasos+4 < plazo:
        z = (2*z-1)//3
        pasos += 1
    pares = {1: 1, 2: 0, 5: 2, 7: 3, 8: 4}[z % 9]
    if pasos+pares <= plazo:
        return z << pares, pasos+pares
    return None


def con_bajadas(m, plazo):
    """Devuelve x, duración ordinaria y palabra de bajadas hasta m."""
    if m <= 0 or m % 3 == 0 or plazo < 0:
        raise ValueError((m, plazo))
    z, cola = m, ""
    if m % 9 == 4:
        z, cola = (4*m-1)//3, "D"
    if plazo < 5:
        pares = {1: 1, 2: 0, 5: 2, 7: 3, 8: 4}[z % 9]
        return z << pares, 0, "P"*pares+cola
    b, j = directo(z, plazo)
    return b, j, cola


def tabla():
    # Sube de InversaHuellas con el filtro necesario de OchoHuella.
    semilla = (3280, 6**18)
    vistos = {semilla}
    cola = [semilla]
    for r, s in cola:
        if s % 24:
            raise ValueError((r, s))
        candidatos = [(2*r, 2*s)]
        if r % 3 == 1:
            candidatos.append(((4*r-1)//3, 4*s//3))
        if r % 2:
            candidatos.append(((3*r+1)//2, 3*s//2))
        if r % 4 and r % 8 != 5:
            candidatos.append((2*r+1, 2*s))
        for a, b in candidatos:
            if a > 2200*3280 and b >= 2200*6**18:
                continue
            if (a, b) not in vistos:
                cola.append((a, b))
                vistos.add((a, b))
    return sorted(cola)


def arbol(pares, nivel=1):
    if not pares:
        return ".v"
    i = len(pares)//2
    r, s = pares[i]
    salto = "\n"+"  "*(nivel+1) if nivel < 8 else " "
    return (f"(.n {r} {s}"+salto+arbol(pares[:i], nivel+1)
            +salto+arbol(pares[i+1:], nivel+1)+")")


def comprobar():
    datos = tabla()
    texto = Path(__file__).with_name("TablaOrigenes.lean").read_text(encoding="utf-8")
    fuente = texto.split("def tabla : Arbol :=\n  ")[1].split("\n\ndef m ")[0]
    if arbol(datos) != fuente:
        raise ValueError("El árbol difiere del certificado")
    print("Tabla", len(datos), len({a for a, b in datos}), len({b for a, b in datos}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operacion", choices=["tabla", "comprobar", "origen"])
    parser.add_argument("--objetivo", type=int)
    parser.add_argument("--plazo", type=int)
    args = parser.parse_args()
    if args.operacion == "tabla":
        print(arbol(tabla()))
    elif args.operacion == "comprobar":
        comprobar()
    else:
        if args.objetivo is None or args.plazo is None:
            parser.error("Se requieren --objetivo y --plazo")
        print("Directo", directo(args.objetivo, args.plazo))
        print("Con bajadas", con_bajadas(args.objetivo, args.plazo))
