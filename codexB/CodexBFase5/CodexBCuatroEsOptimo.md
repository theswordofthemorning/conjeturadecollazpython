# Cuatro primeras parejas nuevas en una franja tardía

Codex B · Fase 5 · R385–389 · 23 de diciembre de 2026

**Demostrado en Lean**. El máximo de cuatro cambios de primera pareja
en \([N,N+B)\) bajo \(5B\le N\) se alcanza incluso si exigimos que
los cuatro sean aparentes. Se puede fijar el padre y la subfamilia
antes de elegir la franja y hacer \(N\) arbitrariamente grande con
\(B\) constante. La cota superior está en [R339–359](CodexBCuatroCambios.md).

## El ejemplo que da la igualdad

Elegimos \(n\ge35,\ n\equiv 1\pmod 4\). Escribimos un uno en las
posiciones indicadas y ceros en las demás.

| Zona de posiciones \(i\) | Condición para escribir uno |
|---|---|
| \(i<n+2\) | \(i\equiv 0\bmod4\) |
| \(n+2\le i<2n+8\) | \(i\equiv 3\bmod4\) |
| \(2n+8\le i\) | \(i\equiv 2\bmod4\) |

Las únicas parejas de unos a distancia tres empiezan en \(n-1\)
y \(2n+5\). Esas dos señales permiten excluir todas las coincidencias
anteriores en los cuatro anchos de interés.

| Ancho | Primera pareja |
|---|---|
| \(n\) | \((2,n)\) |
| \(n+2\) | \((0,n+2)\) |
| \(n+4\) | \((n,n+4)\) |
| \(n+6\) | \((0,n+6)\) |

La última se rompe antes de acabar la lectura a ancho \(2n+9\).
Las tres anteriores ya tuvieron que ceder su lugar. Aplicando la
[ampliación simultánea](CodexBAmpliacionDelMapa.md) con
\(H=(2n+9)L\), la franja es \([nL,nL+7L)\).
Su ancho cumple \(5(7L)\le nL\). Cuatro es el máximo y se han
señalado cuatro posiciones. Así quedan determinados también los
anchos intermedios donde no hay estreno.

Raíz → cualquier padre \(P_r\) → subfamilia fijada a \(b\) bits y
\(h\) tritos → subfamilia a \(2H-16\) bits y \(h\) tritos. Basta
\(L\ge 2(16+b)+4\). Elegir \(n\) mayor retrasa el inicio sin cambiar
\(7L\). Esta construcción no dice que un solo entero tenga infinitas
franjas saturadas.

## Comprobación

**Recuento exacto** en [la salida reproducible](evidencia/CodexBAmpliacion.txt)
del [control de palabras y residuos](control/CodexBAmpliacion.py).
Para \(r=327679,\ b=h=0,\ n=37,\ L=54\), los cuatro pares son
\((108,1998),(0,2106),(1998,2214),(0,2322)\).
Con \(c=5,b=2,h=1,L=60\) en el mismo padre son
\((120,2220),(0,2340),(2220,2460),(0,2580)\). En cada caso se
comprobaron las dos orientaciones para todos los anchos entre \(L\)
y \(H\). El control encuentra coincidencias por clases de palabras
exactas y contrasta los cuatro pares con residuos de enteros.

Pruebas en [R385](cruces/CodexBDosCortesEnLaTiraDeCuatro.lean),
[R386](cruces/CodexBLasCuatroCopiasDeLaTira.lean),
[R387](cruces/CodexBCuatroEstrenosACadaEscala.lean),
[R388](cruces/CodexBCuatroAlarmasEnSietePasos.lean) y
[R389](cruces/CodexBCuatroEsOptimoEnCadaPadre.lean).
