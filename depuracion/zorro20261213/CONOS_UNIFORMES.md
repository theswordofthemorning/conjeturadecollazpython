# Ratón y Leonas · Una inducción sobre el número de antepasadas

16 de diciembre de 2026 · [Copa completa](ESCALAS.md) · [Tamaño de las tablas](TABLAS_CONOS.md) · [Evidencia](evidencia_conos.txt)

Trabajamos en los positivos, con T(n)=n/2 para pares y (3n+1)/2 para impares, continuando después de 1. Para a y N positivos escribir

    πₐ(N) = #{1≤x≤N : Tⁱ(x)=a para algún i≥0}.

El corte se aplica sólo al origen. El camino intermedio puede salir de [1,N] y el reloj es libre. Se cuenta una vez cada x. Si una tabla de las que se describen más abajo tiene mínimo m>0 y máximo K y pasa el control de exponente s, se obtiene

    πᵧ(N) > m/(5K) · (N/(43y))ˢ     si 3∤y y N≥43y.

La constante es común incluso si y es par o periódico. La prueba se basa en las filas de [Krasikov y Lagarias, ecuaciones 2.8 a 2.15](https://www.impan.pl/shop/en/publication/transaction/download/product/81918#page=5). Aquí el argumento que pasa de las filas al recuento se hace directamente a N fijo. [EntradasConos](EntradasConos.lean), [MinimoConos](MinimoConos.lean), [FilasConos](FilasConos.lean), [RaicesConos](RaicesConos.lean) y [UniformeConos](UniformeConos.lean) lo formalizan en Lean para exponentes racionales, condicionado a las filas finitas.

## 1. Qué disminuye

Llamar raíz a un a≡2 módulo 3, positivo, que no vuelve a sí mismo en un número positivo de pasos. Puede llegar más adelante a un ciclo. La primera antepasada es siempre 4a. Se añade, según el resto, la segunda de la tabla.

| a módulo 9 | Segunda antepasada b | Trayecto desde b | a/b |
|---|---|---|---|
| 2 | (4a−2)/3 | b → (2a−1)/3 → a | >3/4 |
| 5 | Ninguna | | |
| 8 | (2a−1)/3 | b → a | >3/2 |

Todas son raíces. Una antepasada periódica haría periódico a a. Además 4a llega por 2a. El otro camino pasa por un impar que entra en a. Quien visita uno de los dos inicios no puede visitar el otro antes de a, ni después porque a volvería a sí mismo. Tampoco a visita ninguno de ellos. Al incluir x=a se obtiene, para a≤N,

    1 + π₄ₐ(N) + π_b(N) ≤ πₐ(N),

omitiendo el último sumando si no hay b. Por tanto **cada petición tiene estrictamente menos visitantes hasta N**, incluso si b<a. El argumento no requiere que la órbita de a baje.

## 2. Las filas que bastan

Tomar s=p/q, 0<p≤q enteros. Con D positivo, elegir A,B,C enteros no negativos tales que

    A/D ≤ (1/4)ˢ,    B/D ≤ (3/4)ˢ,    C/D ≤ (3/2)ˢ.

Elevar a q permite contrastar sólo enteros. Sea c(a) una función sobre los positivos de resto 2 módulo 3 con m≤c(a)≤K. Exigir para tales a

    D c(a) ≤ A c(4a) + E c(b),

con E=B, 0, C para los restos 2, 5, 8 respectivamente. En el caso sin b se omite el término.

**Inducción.** Para toda raíz a≤N se cumple πₐ(N)>c(a)(N/a)ˢ/(5K). Si 4a>N el segundo miembro es a lo sumo 4/5 y se cuenta a. En otro caso las antepasadas están dentro del corte. Por el descenso del apartado 1 se puede aplicar la hipótesis en cada una. Al sumar, sacar (N/a)ˢ/(5K) y aplicar la fila correspondiente se obtiene la tesis.

La versión Lean prueba primero que M c(a)<5KL πₐ(N) para enteros M≥0, L>0 con M^q a^p≤L^q N^p. A la antepasada 4a se pasa con (MA,LD), a la segunda con (ME,LD). Usar M=5Kπₐ(N), L=c(a) da por contradicción la desigualdad estricta de potencias. Así no se necesita una biblioteca de números reales.

## 3. Un control finito para todas las raíces

Para k≥2 fijar t=3^(k−2). Las 3t variables vⱼ representan c(3j+2), con periodo 9t en a. Al cambiar a por a+9tn, el resto de 4a no varía y el de b puede cambiar por un múltiplo de 3t. Por eso en una fila con r=a mod 9t basta sustituir c(b) por el mínimo entre las tres posiciones b(r), b(r)+3t, b(r)+6t, leídas módulo 9t. [FilasConos](FilasConos.lean) comprueba el levantamiento a todo a.

Por ejemplo, con k=3, s=3/5, D=2²⁴ y (A,B,C)=(7302707,14117462,21398072), sirven las nueve entradas

    1467, 625, 959, 1259, 634, 1867, 1436, 542, 1453.

[RaicesConos](RaicesConos.lean) comprueba toda esta tabla con el núcleo de Lean. [El control independiente](control_conos.py) recorre también las 27 filas sin tomar mínimos y comprueba que el verificador rechaza un cero, una desigualdad falsa y una longitud incorrecta. Para las tablas grandes se usan [dos programas separados](TABLAS_CONOS.md).

## 4. Un destino cualquiera coprimo con 3

Dado y con 3∤y, elegir dos impares distintos u coprimos con 3 con 3u+1=2ʲy, 1≤j≤6. Sirven respectivamente los pares de exponentes (2,4), (1,3), (2,6), (3,5), (4,6), (1,5) para y de resto 1, 2, 4, 5, 7, 8 módulo 9. Las trayectorias entre u e y sólo tienen pares intermedios.

A lo sumo uno de esos dos impares puede ser visitado por y. Tal visita obligaría a que y fuese periódico y el impar sería el último impar antes de y en el ciclo. [La unicidad](ConosEscalas.lean) vale también cuando y es par. Por tanto hay un u que y no visita. Es aperiódico porque llega a y. Tomar a=u si u≡2 módulo 3 y a=2u en otro caso. Se obtiene una raíz a≤128y/3≤43y que visita y.

La inclusión de visitantes da πᵧ(N)≥πₐ(N) y concluye la cota anunciada. [UniformeConos.uniforme](UniformeConos.lean) certifica exactamente

    m^q N^p < (5K πᵧ(N))^q (43y)^p.

Si 3 divide a y, las entradas anteriores a la primera visita a y sólo pueden dividir por dos, pues el paso impar nunca deja un múltiplo de tres. Por eso se impone la restricción. Toda clase de reunión sí contiene un entero coprimo con tres. Basta quitar los doses de cualquier miembro y avanzar un paso impar.

## 5. Aprovechar el margen

Si cada fila entera tiene margen al menos uno, las filas reales valen también para s+δ con δ>0 suficientemente pequeño. En efecto al aumentar s en δ los tres factores reales se multiplican por al menos 4^(−δ)≥1−2δ. Si 0<δ≤1/(4DK+4) y s+δ≤1, queda (1−2δ)(D c(a)+1)>D c(a). El mismo argumento de inducción del apartado 2 con factores reales da para cada y coprimo con tres

    πᵧ(N) ≥ cᵧ N^(s+δ)

desde N≥43y con cᵧ>0. En particular πᵧ(N)≥Nˢ para todo N suficientemente grande según y. Este uso del margen y las consecuencias asintóticas tienen prueba escrita.

El resultado controla el tamaño mínimo de una componente, sea la del 1 o una posible componente ajena. No impide que coexistan dos de tamaño sublineal. Para cerrar hace falta limitar cuántos orígenes pueden quedar fuera de una de ellas.
