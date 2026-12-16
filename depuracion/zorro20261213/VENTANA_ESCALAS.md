# Ratón y Leonas · Cuánto puede tardar en reaparecer una banda con muchos fallos

15 de diciembre de 2026 · [Copa completa](ESCALAS.md) · [Una banda](MULTIPLICIDAD_BANDA.md) · [Traslado](TrasladoBandas.lean) · [Cotas enteras](VentanaEscalas.lean) · [Evidencia](evidencia_ventana_escalas.txt)

**Para cerrar la copa basta controlar grupos finitos de bandas que empiecen arbitrariamente lejos.** En cada grupo se exige la cota de exponente 0,84 sólo en los inicios Y, 2Y, 4Y, …, hasta Y⁴¹. Los grupos pueden estar separados por huecos tan grandes como se quiera. La constante debe ser común a los grupos elegidos.

T divide por dos los pares y lleva cada impar a (3n+1)/2. Se continúa tras el 1. Escribir u∼v cuando dos iterados de T coinciden, con relojes independientes. Sea g(a) la clase de reunión de 2a−1. Para Y entero positivo definir

    B(Y) = #{q≡11 mod 12, Y≤q≤18 874 368Y, g(q)≠g(2q)}.

Por [la equivalencia de la clase 11](CONSULTAS_NUEVE.md), q=12k+11 cuenta un fallo exactamente si 9k+8 y 81k+74 jamás se reúnen. Un procedimiento suficiente de reunión puede sobrestimar B contando todo lo que deje abierto.

**Si Collatz es falsa, entonces**

    max { B(2ⁱY)/(2ⁱY)^0,84 : i≥0 entero, 2ⁱY≤Y⁴¹ } → +∞   cuando Y→∞.

Esto incluye ciclos distintos del de 1 y trayectorias divergentes. Mejora la [alternativa de límite superior acumulado](ESCALAS.md) al dar un extremo para la reaparición y al contar en bandas. No se afirma esa divergencia para cada banda individual. La extensión hasta Y⁴¹ usa la cota de Rhin. Al final se da otra opción hasta Y⁷ en inicios elegidos por aproximantes de un giro.

## 1. Conservar todos los orígenes al pasar a una banda

Colorear cada positivo según llegue o no a 1. Sea P(Y) el menor de los dos recuentos entre 1 y Y. Si hay un positivo que no llega, la [prueba de los conos disjuntos](ESCALAS.md#la-obstrucción-en-el-exponente-084), con [Krasikov y Lagarias, teorema 6.1](https://www.impan.pl/shop/en/publication/transaction/download/product/81918#page=18), da

    P(Y)/Y^0,84 → +∞.

Se necesita llevar ambos colores a una misma escala sin perder un factor logarítmico al quitar los doses. Escribir n=2ᵏa con a impar. Si 3∤n usar x=n y marca t=0. En otro caso usar x=2ᵏ(4a+1) con marca t=1. Ambos impares a y 4a+1 se reúnen, pues 3(4a+1)+1=4(3a+1). En ambos casos 3∤x y x≤5n.

Elegir j∈{1,2,3,4} con 2ʲx igual a 4 o 7 módulo 9. Para x igual a 1, 2, 4, 5, 7, 8 módulo 9 sirven respectivamente 2, 1, 2, 3, 4, 1. El impar y=(2ʲx−1)/3 es coprimo con 3, tiene el color de n y no supera 80Y/3. Con X=36Y, [situar](SemillasBanda.lean) da un índice X≤b<4X tal que el siguiente impar de 2b−1 es y.

De b se recupera y. Con la etiqueta 4t+j−1 se recuperan x y t. En el segundo caso v₂(x)=k, luego n=(x−2ᵏ)/4. Por tanto **cada b recibe a lo sumo ocho orígenes**, aun si comparten la parte impar. [TrasladoBandas.lean](TrasladoBandas.lean) demuestra la construcción y la unicidad dada la etiqueta.

## 2. Cuánto cuesta pasar de un colorido al siguiente

Poner L=1+⌊log₃(4X)⌋. Sean E los fallos de g(a)=g(2a) en [4Y,1536Y] y D los de g(a)=g(a+1) en [X,4X]. Por [la cuenta de caminos](MULTIPLICIDAD_BANDA.md) se tiene

    E≤120B(Y),    D≤648LE.

Para 2X<b≤4X los cambios g(b)≠g(⌈b/2⌉) son a lo sumo 27B(Y). En efecto, por [las dos hijas](DOS_HIJAS.md) cada uno carga una consulta b/16≤q≤6144b, dentro de la banda de Y, y cada consulta recibe a lo sumo 27 cargas compatibles.

Conservar los índices en (X,2X] y enviar los de (2X,4X] a su mitad redondeada hacia arriba. Se pierde el posible índice X. Cada índice recibe como máximo tres. Si M es el menor recuento de los dos colores en (X,2X], queda

    P(Y) ≤ 8·(1+27B(Y)+3M).

Usar el círculo de longitud uno y la función f_Y(t) que da el color de 2⌈X·2ᵗ⌉−1, 0≤t<1. Se pueden ignorar extremos de medida cero. Cada celda tiene longitud entre 1/(2X) y 2/X. Sea m la longitud del color de menor medida. Entonces m≥M/(2X) y ese color forma a lo sumo D+1 intervalos. Al duplicar la escala, los cambios de hija anteriores dan

    distancia(f_Y,f_2Y) ≤ 54B(Y)/X,

donde la distancia es la longitud del desacuerdo. Importa usar el techo en todas las escalas para evitar pagar D en cada duplicación.

Para α=log₂(3/2), denotar por ε(Y) la distancia entre f_Y y su giro por α. Con la parte entera, la [comparación local del giro](MULTIPLICIDAD_BANDA.md#3-el-giro-que-impide-tener-pocas-separaciones) cuesta a lo sumo (8D+6E)/X. Cambiar de parte entera a techo en cada extremo cuesta a lo sumo 2D/X por extremo. Así

    ε(Y) ≤ (12D+6E)/X ≤ (933120L+720)B(Y)/X.

## 3. Una desigualdad finita entre dos extremos

Fijar Z=2ᵈY y un racional reducido p/q con |α−p/q|≤1/q² y q≥12(D+1), usando el D de la banda inicial. Poner

    τ = Σ_{0≤i<d} 54B(2ⁱY)/(2ⁱX).

Entonces

    m ≤ 8τ + 2q ε(Z),
    P(Y) ≤ 8+216B(Y)+384Xτ+96qX ε(Z).

En efecto, para cada t, los q puntos t+jα con 0≤j<q distan a lo sumo 1/q de la malla t+jp/q. Un intervalo de longitud u recibe a lo sumo qu+3 puntos, ensanchándolo por ambos extremos. La unión del color minoritario recibe como máximo qm+3(D+1)≤3q/4. Para cada t de ese color, al menos un cuarto de los giros sale de él. Al integrar, el promedio de las distancias de f_Y a sus q giros es al menos m/4.

Por la desigualdad triangular la distancia entre f_Y y f_Z es a lo sumo τ. Para comparar f_Y con su giro jα, cambiar primero a f_Z, hacer los j giros allí y volver. El coste es a lo sumo 2τ+jε(Z). Al promediar se obtiene la primera desigualdad y al usar M≤2Xm se obtiene la segunda. **La comparación de las escalas se paga dos veces en total**, por larga que sea la lista de giros. Ésta es la razón de que los dos extremos puedan aportar información distinta.

## 4. Elegir el extremo final

Suponer para algún K fijo y una sucesión ilimitada de Y que B(W)≤K·W^0,84 en los inicios W=2ⁱY hasta Y⁴¹. Tomar Z el último de ellos, mayor que Y⁴¹/2. Entonces

    τ=O_K(Y^(−0,16)),    D=O_K(Y^0,84 ln Y),
    ε(Z)=O_K(Y^(−6,56) ln Y).

La primera estimación suma una progresión geométrica. Para el racional, poner H=⌊Y^6,399⌋. El principio del palomar sobre los H+1 puntos jα módulo uno da 1≤q≤H y un p con |qα−p|≤1/H. Tras reducir se conservan ambas desigualdades. El denominador debe crecer, pues α es irracional.

Por [Rhin, p. 160, ecuación (8)](https://doi.org/10.1007/978-1-4757-4267-1_11), con [las condiciones revisadas](../cst20260930/revision_rozier_20261016/REVISION.md), para todo q suficientemente grande se tiene ‖qα‖≥(2q)^(−7,616). Se usa la forma q ln 3−(p+q) ln 2 y la división por ln 2. Por tanto q≥H^(1/7,616)/2. Como 0,84·7,616=6,39744<6,399 se cumple q≥12(D+1) desde cierto umbral. Además qε(Z)=O_K(Y^(−0,161) ln Y)=o(Y^(−0,16)).

La desigualdad finita obliga a P(Y)=O_K(Y^0,84) en esos inicios. Contradice el crecimiento del apartado 1 si hay dos colores. Queda demostrada la alternativa. El margen admite en lugar de 41 cualquier exponente estrictamente mayor que 1+0,84·7,616/0,16=40,984. El umbral de inicio no se ha hecho efectivo.

### Inicios elegidos sin la cota de Rhin

Tomar cualquier sucesión de racionales reducidos p/q con |α−p/q|≤1/q² y q creciente hacia infinito. Existen por el mismo argumento del palomar. Fijar Y=⌊q^(10/9)⌋. De fallar Collatz, el máximo de B(W)/W^0,84 sobre W=2ⁱY≤Y⁷ también debe tender a infinito a lo largo de esos inicios. En efecto q es de orden Y^0,9. Bajo una cota uniforme en una subsucesión, q≥12(D+1) y qε(Z)=O_K(Y^(0,9−1,12) ln Y)=o(Y^(−0,16)). La misma contradicción usa ahora sólo la entrada externa de Krasikov y Lagarias.

## 5. Alcance y contraste

El requisito se aplica a los fallos de reunión del mismo par de enteros, sin límite en los relojes. La prueba no da un algoritmo para decidirlos. Se puede usar un certificado más exigente que la reunión y cobrar como fallo cada caso sin decidir. El [plazo de un quinto adicional](PLAZO_QUINTO.md) deja demasiados de esos casos. Para aprovechar la ventana conviene examinar el coste ponderado τ y el último giro por separado. Una cota uniforme en cada banda es suficiente y la desigualdad finita también permite recuentos irregulares.

Lean 4.32.2 comprueba la codificación de orígenes, la recuperación, la inclusión local, las cuentas enteras del giro y los márgenes. La medida de los intervalos, la comparación de las dos escalas, las cotas asintóticas y los resultados externos quedan fuera de Lean. Con SemillasBanda y DosHijas compilados en LEAN_PATH, ejecutar

    lean -o "$directorio/TrasladoBandas.olean" TrasladoBandas.lean
    lean VentanaEscalas.lean
    python3 -B control_ventana_escalas.py --limites 1 9 81 1024 65536 --celdas 9

[El control independiente](control_ventana_escalas.py) recupera los orígenes sólo con el índice y la marca y comprueba la intersección real de las trayectorias. En Y=65536, 151 destinos reciben las ocho marcas. El segundo control usa dos coloridos binarios de malla, giros racionales y los dos errores extremos permitidos. En 1 015 008 comparaciones se verificaron el promedio inferior, la desigualdad triangular sumada y el margen final. Son ensayos finitos del argumento, sin suponer que un colorido arbitrario provenga de Collatz.
