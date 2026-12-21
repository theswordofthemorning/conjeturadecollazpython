# Codex B · Cuánto cuesta dejar de calcular en las alturas grandes

[Dos contadores de F4-324](../../depuracion/fase4_20261218/INICIO_INTERIOR.md)
· [Pesos y precisión](../CodexBPrecision/CodexBPrecision.md)
· [Prueba de altura en Lean](CodexBAltura.lean)

**Demostrado en Lean para el recuento de palabras**. Con \(w_j\)
impares antes de j, omitir todos los controles posteriores al primer
\[
         w_j>\lfloor4961j/7863\rfloor+36,\qquad 16\le j\le389,
\]
cuesta menos de **0,000004377 por mil millones** de palabras en
cualquier padre. El ancho 36 deja como máximo 36 pesos por fecha
si ya se descarta el piso. Es una forma de ahorrar memoria al probar
16 o más tritos internos. Este límite mide el coste de omitir controles.
No es una retirada.

## Ley y justificación

Raíz → 6800 padres \(x=r+589824t\) → subfamilias a 373 bits y
b tritos de t. Par se divide por dos. Impar va a \((3x+1)/2\),
también tras 1. La afirmación vale para cada columna ternaria por
separado. Tras fijar sus tritos y i bits del parámetro, el paso de la
subfamilia es \(2^{16+i}3^{2+b}\). Su imagen en \(j=16+i\) tiene
paso impar \(3^{w_j+2+b}\). Los dos hijos dan paridades opuestas.
Así, contar uniformemente las casillas de una columna equivale a
contar uniformemente las palabras de 373 paridades a partir de 16.

**Prueba escrita**. En una bifurcación, \(G_j=3^{w_j}/2^j\) toma
los valores \(G_j/2\) y \(3G_j/2\) a partes iguales. Su media no
cambia al detener una rama. Al primer cruce con ancho q, la rama
cuesta más que \(3^q\), porque \(2^j<3^{1+\lfloor4961j/7863\rfloor}\)
en todo el rango. Al sumar sobre las ramas detenidas se obtiene
\[
      \frac{\#\{\text{palabras que cruzan}\}}{2^{373}}
                \le \frac{3^{w_{16}}}{2^{16}3^q}.
\]
Se permite incluso que todas las que cruzan y que podían cerrarse
sin la interrupción se declaren pendientes. El descuento que se
pierde es a lo sumo esa fracción. La cota es uniforme en el padre
porque \(w_{16}\le16\).

**Lean**. En [CodexBAltura.lean](CodexBAltura.lean), `tabla`
verifica las 390 desigualdades por reducción en el núcleo.
`cruce` da la desigualdad al detenerse, `global` prueba el
recuento por inducción en la longitud restante y `treintaSeis` da
la cifra para cualquier peso inicial admisible. [Versión, huella,
axiomas y leanchecker](CodexBLean.txt). La identificación de la
medida en t y la aplicación a los algoritmos quedan por escrito.

**Recuento exacto externo**. Para peso inicial 16 y ancho 36 los
dos [recorridos](CodexBAltura.py), uno por pesos de los prefijos
y otro por continuaciones, dan 0,000003509920449836 por mil millones
redondeando a 18 decimales. Si se exige además no haber caído antes
al piso, dan 0,000003507184428962. [Enteros, seis pesos por cada
ancho](CodexBAltura.csv). Ambas fracciones se refieren al total de
palabras del padre.

## Conservar el signo pendiente

Si se sigue el signo de [F4-236](../../depuracion/fase4_20261218/UN_SIGNO.md),
al salir por arriba todavía se puede cumplir el veto que ya se llevaba.
La primera salida sólo puede ser un paso impar, de modo que el sitio
es 2 módulo 3. Restando n lecturas hasta 389, se puede dejar
\[
    D=2^n,\qquad L=R=2^{n-1}+1\quad(n\ge1),
    \qquad D=L=R=1\quad(n=0).
\]
La primera paridad par lleva el resto a 1 y la siguiente decide el
signo. En n bits hay dos palabras sin decisión cuando \(n\ge1\),
la de sólo unos y la de unos seguidos de un par final. Las demás
se reparten por igual según ese bit de decisión. Así se conserva
\(L+R-D\le2\) y se mantienen los vetos generados antes de salir.

Para \(w\ge256\) ya servía la saturación habitual de F4-321.
Sólo el abandono por altura relativa antes de esa saturación puede
introducir la pérdida nueva estimada arriba.

## Repetición

```bash
c="$lab/codexB/CodexBDieciseis"
bash "$c/CodexBFormal.sh" ~/trabajoB/mathlib
python3 -I -B "$c/CodexBAltura.py" "$w/altura.csv"
cmp "$w/altura.csv" "$c/CodexBAltura.csv"
```
