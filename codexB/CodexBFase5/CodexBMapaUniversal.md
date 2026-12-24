# Todas las V de una subfamilia

Codex B · 23 de diciembre de 2026 · R479–485 · [Inicio](README.md) ·
[Capas y escapes](CodexBCapasDeEscape.md) · [Primera V de cada clase](CodexBPrimeraUveDeCadaClase.md)

**Demostrado en Lean.** Hay una descripción exacta de dónde puede
formarse una primera V. Su parte común a todas las subfamilias es
inmensa. En ella, decidir si falta una V concreta equivale a decidir
si el vértice pertenece a un ciclo. La ausencia de una V en una
muestra finita de viajeros tiene muchas otras explicaciones.

## Qué mapa consideramos

Usamos \(T(x)=x/2\) para x par y \(T(x)=(3x+1)/2\) para x impar.
Dos relojes arrancan en cero. La primera V entre dos números distintos
exige que el encuentro sea mínimo en **ambos** relojes entre todos
los posibles cruces, incluidos los que tienen desfase. Una pareja
puede carecer de tal mínimo.

Desde la raíz de los naturales elegimos un padre de los 6800,
\(P_r(t)=r+589824t\), y cualquier subfamilia a b bits y h tritos de
profundidad. Fijamos \(a=P_r(c)\) y dejamos variar

\[
S=\{a+589824\cdot 2^b3^h i : i\ge0\}.
\]

En este mapa se permite escoger cualquier pareja de S para cada
vértice. La pareja cambia con el vértice.

## La lista completa

Una candidata z cumple al menos una de estas condiciones.

| Lugar | Cómo se produce |
| --- | --- |
| \(z\equiv2,8\bmod9\) | Se entra por \(2z\) y por \((2z-1)/3\). Ambos son enteros ajenos a los múltiplos de tres. |
| \(z\in S,\ 3\nmid z\) | Un viajero empieza allí y otro llega a z. |
| \(z=T(x),\ x\in S,\ 3\mid x\) | El primero llega desde x y el otro desde \(2z\). |

**Hay primera V en z si y sólo si z está en la lista y nunca vuelve
a sí mismo.** Un punto que llega más tarde a un ciclo puede ser una
V perfectamente válida. Por ejemplo 8 llega a 1 y aun así es una V.

Los viajeros iniciales son impares. Tras el primer paso nadie pisa
un múltiplo de tres. De ahí salen las excepciones en los extremos de
las ramas. Para un cruce interior, la aritmética de los dos predecesores
da exactamente los dos restos de la primera línea. Si z vuelve a sí
mismo, se puede retroceder por el lado cíclico, o reutilizar una
entrada anterior, alterando el mínimo requerido. La prueba precisa
usa la caracterización de [R458–464](CodexBUvesEnLaVentana.md).

## Un solo plazo para todo S

Sean \(D=16+b,\ A=T^D a,\ Q=\mathrm{peso}(D,a)+h+2\), donde el
peso cuenta los pasos impares. Definimos

\[
K=D+\max(2\cdot3^Q,\ \lfloor\log_2(3A)\rfloor+2).
\]

Para **cada** fecha \(k\ge K\), la imagen \(T^k(S)\) es exactamente
el conjunto de los positivos que no son múltiplos de tres. Para
cualquier destino de ese conjunto hay un origen que lo alcanza con
peso \(\mathrm{peso}(D,a)+1\). Al quitar la cabecera de D pasos,
queda la progresión \(A+3^Q i\). La posición de un único paso impar
en el tramo libre permite escoger el resto que hace falta.

Aplicado por separado a los dos predecesores, esto da las dos ramas
a fecha \(k+1\). En los casos de borde basta llegar hasta \(K+2\).
Por tanto todas las verdaderas V del mapa completo ya tienen testigos
a más tardar en ese plazo, que puede ser enorme. **El plazo limita
el tiempo de los viajeros elegidos. Sus valores iniciales siguen
sin cota común.** Además, para reconocer una V en el dibujo truncado
antes de las vueltas se necesita saber qué puntos son periódicos.
Tener dibujados dos trazos no proporciona esa decisión.

## Una sección que detectaría cualquier otro ciclo

Miramos \(p(n)=18n+8\). Todos esos puntos son candidatos en toda
subfamilia. El máximo de un ciclo positivo distinto del de 1 y 2
tendría esa forma. Sus dos predecesores dentro del ciclo deben ser
impares, pues una entrada por división desde un número mayor contradice
la maximalidad. Las congruencias y el hecho de que el máximo es par
dan el resto 8 módulo 18.

| Propiedad del mapa completo en \(p(n)\) | Afirmación equivalente |
| --- | --- |
| Hay V en cada posición | Sólo hay ciclo positivo de 1 y 2 |
| Hay V desde algún índice en adelante | Los puntos periódicos están acotados |
| La secuencia de presencia y ausencia de V es finalmente periódica | Los puntos periódicos están acotados |

Para la última línea, ningún conjunto de puntos periódicos contiene
una progresión aritmética infinita de paso positivo. En él, toda
iteración fija de T es inyectiva. La [cota de la imagen](CodexBDosLimitesDelMapa.md)
impide esa inyectividad sobre progresiones arbitrariamente largas
con paso fijo. Una sola ausencia repetida indefinidamente violaría
la cota. La presencia universal aún permitiría órbitas que escapen
sin repetición.

## Archivos de prueba

- [R479, imagen en tiempo fijo](cruces/CodexBAUnaHoraTodosLosDestinos.lean).
- [R480, necesidad de los tres casos](cruces/CodexBLosTresLugaresDeUnaCandidata.lean).
- [R481, realización de las candidatas](cruces/CodexBElMapaUniversalDeUnaSubfamilia.lean).
- [R482, caracterización de cada V](cruces/CodexBTodasLasPrimerasUvesDeUnaSubfamilia.lean).
- [R483, máximos de los ciclos](cruces/CodexBTodoCicloDejaUnOcho.lean).
- [R484, obstrucción a las progresiones](cruces/CodexBNingunaProgresionCabeEnLosCiclos.lean).
- [R485, lectura de la fila](cruces/CodexBLaFilaDeLosDieciocho.lean).
