# Cuántos miembros de cada familia siguen sin un menor

[Mapa de Omar](MAPA_FAMILIAS.md) · [Prueba auxiliar](BARRERA_INVERSA.md) · [Parte formalizada](VentanaFamilias.lean) · [Control entero](ventana_familias.py) · [Las 96 filas](evidencia_ventana_familias.txt)

**Resultado.** En cada una de las 96 familias se conoce el orden de la cantidad de miembros que, tras h pasos, siguen sin reunirse con ningún miembro menor de su propia familia. El menor dispone de tiempo ilimitado. Para cada h existen muchos de esos casos en las 96 filas a la vez, asociados a los mismos sitios. Se puede garantizar que se resuelvan en una cantidad adicional acotada de pasos. Esta última garantía corresponde a la población construida.

## Un ejemplo del cambio de visitante

Sea T(n)=n/2 si n es par y (3n+1)/2 si es impar. Desde 7227, en la familia 27, los primeros encuentros dependen de qué orígenes se admitan.

| Visitantes admitidos | Origen menor | Pasos desde 7227 | Pasos desde el menor | Sitio |
|---|---:|---:|---:|---:|
| Sólo el anterior | 7131 | 80 | 118 | 20 |
| Cualquier menor de la familia 27 | 4635 | 52 | 26 | 8930 |
| Cualquier positivo menor | 703 | 4 | 26 | 12197 |

En la trayectoria de 7227 el sitio anterior a 8930 es 17860. En cada familia hay un visitante de 17860 que tarda a lo sumo 20 pasos. En cambio, los **mínimos por tamaño** entre todos los visitantes de ese sitio tardan de 43 a 109 pasos según la familia. En la 27 el mínimo es 7227 y tarda 51 pasos. Un visitante en 15 pasos es 267579. La distinción afecta a la base X, que necesita reducir el tamaño.

## Enunciado preciso

Una fila F es cualquiera de las familias Fᵣ={r+96k : k≥0}, con 1≤r≤96. También admitimos como F todo el conjunto de positivos. Para m∈F definimos

    H_F(m) = min { i≥0 : existen a∈F, 0<a<m y j≥0 con Tⁱ(m)=Tʲ(a) }.

El mínimo vacío es infinito. Un encuentro en i≤h se prolonga hasta el sitio Tʰ(m), de modo que basta examinar los antepasados de un solo sitio, con reloj libre. Sea N_F(X,h) el número de m∈F hasta X con H_F(m)>h. Aquí X es un techo de tamaño, distinto de la base X de Omar. Escribimos

    α=log₃ 2,   δ=−α log₂ α−(1−α)log₂(1−α)=0,9499555271…,
    ρ=2^(δ−1)=0,9659065532…,   f(h)=ρʰ/(h+1)^(3/2).

Hay constantes absolutas A,D,c,C positivas con A,D enteras tales que para enteros h≥1, X≥2^(h+A) y cualquier fila F,

    c X f(h) ≤ #{m∈F : m≤X, h<H_F(m)≤h+D} ≤ N_F(X,h) ≤ C X f(h).     (1)

**Simultaneidad.** Hay al menos c X f(h) sitios distintos y en [X,2X) en los que, para cada fila F, su mínimo antepasado m_F(y) de esa fila cumple simultáneamente

    εX < m_F(y) ≤ X,      h < t_F(y) < H_F(m_F(y)) ≤ h+D,

donde ε>0 es absoluto y t_F(y) es el primer tiempo desde ese mínimo hasta y. Desde un mismo sitio posterior Tᴸ(y), con L fijo, se puede certificar la reducción de los 96 mínimos. Más precisamente, ese sitio recibe un visitante de **cada** familia menor que todos los mínimos de y. Si es necesario, se reduce c para que sirva en ambas afirmaciones. Las constantes no se optimizan.

Al tomar primero la densidad en una fila a h fijo, la fracción pendiente tiene orden f(h). Con h=⌊log₂ X⌋−A y X grande, el recuento tiene orden X^δ/(log X)^(3/2). Al tomar exactamente h=⌊log₂ X⌋ se conserva la cota superior. La prueba inferior usa la holgura A. Ninguna de estas cuentas excluye un entero que permanezca sin reducción para siempre.

Para todos los positivos juntos hay un antecedente directo de Weaver, documentado en [el presupuesto de antepasadas](../revision20261210/PRESUPUESTO_DE_LAS_ANTEPASADAS.md#cota-inferior-y-existencia-de-la-densidad). El argumento de abajo incluye una prueba propia de las estimaciones utilizadas. La restricción del visitante a la misma fila, los sitios comunes y los relojes de sus mínimos son las cuestiones específicas del mapa.

## Prueba

### Cota superior para todas las filas

Usamos primero esta cuenta de palabras de paridad de T. Para cada constante fija B≥0, la cantidad de palabras de largo h cuyas pendientes de todos los prefijos son ≥exp(−B) es O_B(2ʰ f(h)). En efecto, la [estimación de tres bloques](BARRERA_INVERSA.md#paseo-centrado-y-extremos) con barrera inferior, aplicada al logaritmo W de la pendiente bajo probabilidad de impar α, da O_B((1+l)/(h+1)^(3/2)) para acabar entre −B+l y −B+l+1. Por la fórmula (2) de esa nota, al pasar de probabilidad a recuento se multiplica a lo sumo por exp(hδ ln2+ηB−ηl). Sumar en l≥0 da lo afirmado. Cada palabra de h pasos fija un solo resto módulo 2ʰ, pues los levantamientos de una paridad a la siguiente tienen pendientes impares sobre el bit libre. Para X≥2ʰ hay a lo sumo 2X/2ʰ orígenes por palabra.

Si algún sitio unitario z de m hasta h satisface 2³⁵z<m, el [mapa de las 96 familias](MAPA_FAMILIAS.md#los-96-visitantes-de-un-mismo-sitio) entrega un visitante menor de cada fila. En efecto, Tʲ(a)=z implica a≤2ʲz. Ser unitario significa no ser múltiplo de tres y se conserva por T.

Sea Pᵢ la pendiente de los primeros i pasos de m. En el primer cruce Pᵢ<2^(−40),

    Tⁱ(m) = Pᵢ (m + ∑_{0≤j<i con salida impar} 1/(3Pⱼ)) ≤ 2^(−40)m + h/3.

Si ya es unidad, sirve salvo m≤2⁴⁰(h+1). Si aún es múltiplo de tres, hasta ahí todas las salidas fueron pares. Al dividir hasta el primer impar y dar su salida, la unidad obtenida es ≤(3/2)·2^(−40)m+1. Sirve con la misma excepción, siempre que esa salida ocurra a tiempo. Si no ocurre hasta h, m es múltiplo de 2ʰ. Las dos excepciones aportan O(h+X/2ʰ)=O(X f(h)) para X≥2ʰ. En el resto sin cruce se aplica la cuenta de palabras con B=40 ln2. Esto prueba la cota superior, incluso pidiendo un solo sitio con visitantes menores de las 96 filas a la vez. También se obtiene la misma cota para quienes no han descendido en h pasos, aplicando el primer cruce directamente sin exigir unidad.

### Sitios donde sólo se llega tarde desde un origen pequeño

Tomar K,c₀ fijos del [lema de la barrera inversa](BARRERA_INVERSA.md), n=h+c₀ y s=⌊αn⌋. Hay al menos b·3ˢ f(h) restos elegidos de y módulo 3ˢ. Se usará un solo camino autorizado por el lema en cada resto. Para y en [X,2X) poner

    U=⌊X/(4K)⌋.

Ningún a≤U positivo llega a y en j≤h, pues todos los prefijos inversos de tal camino tienen ganancia ≤K. La fórmula de los aditivos en el lema da y≤Ka+jK/3≤X/4+hK/3<X, eligiendo A grande en X≥2^(h+A).

Por otro lado la palabra de n pasos llega hacia atrás a z≤3y y un incremento de 3ˢ en y aumenta z en 2ⁿ. Fijar un entero l≥1 con 7·2³⁵(2/3)ˡ≤1/(4K). Exigir z≡−1 módulo 3^(l+1) selecciona exactamente una extensión del resto de y por l+1 cifras ternarias. Así se puede invertir l veces por la rama impar hasta

    w=2ˡ(z+1)/3ˡ−1.

Es positivo y unitario. Como z+1≤7X, se cumple 2³⁵w≤U. Cada familia contiene un visitante de w de tamaño ≤U. Al prolongar los caminos, todo y elegido tiene un antepasado ≤U en cada fila, y todos esos antepasados exigen más de h pasos para alcanzarlo.

### Imponer una caída posterior sin perder el orden de la cuenta

Sea ε>0 pequeño, u=⌊εX⌋≤U. Se elige L=O(1+ln(1/ε)) de modo que en al menos la mitad de los restos módulo 2ᴸ se cumpla

    2³⁵ Tᴸ(y) ≤ u,    X≤y<2X.                              (2)

En efecto, bajo bits justos al menos la mitad de las palabras tienen ≤L/2 impares. Su valor final es ≤2X(√3/2)ᴸ+(3/2)ᴸ, por el aditivo máximo. Basta elegir 2³⁶(√3/2)ᴸ≤ε/4 y después A suficientemente grande para el aditivo y el redondeo. Los restos de y con (2) se combinan por el teorema chino con los elegidos módulo 3^(s+l+1). Como 3ˢ≤2^(h+c₀), aumentando A se tiene X≥2·2ᴸ3^(s+l+1). Cada clase combinada aporta al menos la mitad de su cuenta media en [X,2X). Resultan al menos c₁ X f(h) sitios, donde **c₁ es independiente de ε**. El coste de L sólo afecta al margen de tamaño exigido.

### Quitar los sitios que ya tienen un antepasado demasiado pequeño

Se descarta todo y alcanzable desde algún positivo ≤u, sea cual sea el tiempo. En un recorrido que lo alcance, tomar el último sitio a≤u antes de llegar a y. Desde a hasta y hay más de h pasos por la exclusión de todos los orígenes ≤U a reloj corto. Todos los sitios tras a hasta y superan u. En particular a no desciende en los primeros h pasos. Si A garantiza u≥2ʰ, la cota superior de descenso aplicada a u deja O(u f(h)) posibles a.

Un mismo a puede responder por a lo sumo L de los y descartados. Si llega a dos en tiempos i y j≥i+L, por (2) el sitio en i+L es ≤u y ya no podría ser a la última entrada pequeña hacia el segundo. Por tanto las fechas elegidas caben en L posiciones. Se descartan O(Lε X f(h)) sitios. Como εL tiende a cero y c₁ es independiente de ε, fijamos ε para conservar al menos c₁ X f(h)/2 sitios. Luego se fija A cumpliendo las exigencias acumuladas.

### De cada sitio a sus 96 mínimos

En cada sitio conservado, cada fila F tiene un antepasado mínimo m=m_F(y) por buen orden. Se ha probado u<m≤U y t=t_F(y)>h. Cualquier encuentro con un miembro menor de F en i≤t se prolongaría hasta y, contradiciendo la minimalidad. Por tanto H_F(m)>t. A tiempo t+L se está en Tᴸ(y), que es una unidad por serlo y. Por (2) y el mapa, llegan al mismo sitio representantes de las 96 familias, todos ≤u. Así

    h < t < H_F(m) ≤ t+L.

Para cada fila fija, un mismo m puede ser mínimo de a lo sumo L sitios conservados. Si llega a uno y L o más pasos después a otro, el segundo ya es alcanzable desde un entero ≤u por (2). Esto está excluido aun si aquel entero pertenece a una fila distinta.

Por último, para un entero fijo J, si alguna de las 97 elecciones de F da t>h+J, ese m está entre los N_F(X,h+J) pendientes. Por la cota superior, subiendo A para que X≥2^(h+J), el número de sitios así perdidos es ≤97 L C X f(h+J)≤97 L C ρᴶ X f(h). Elegir J suficientemente grande conserva al menos c₁ X f(h)/4 sitios válidos para todas las filas. Con D=J+L, y dividiendo por L al contar orígenes, se obtienen (1) y la simultaneidad. La elección de J ocurre después de fijar ε y L. Todas las restricciones sobre A son entonces constantes.

### Densidad y alcance

Para h fijo y tiempo de visitante acotado, la existencia de una reunión de un menor de F se decide por un número finito de congruencias e inequaciones afines. Tiene densidad. El [lema de imagen de un intervalo](../revision20261209/VISITAS_SIN_TOPE.md#cuántos-puntos-pueden-recibir-visitas-tardías) acota el error de quitar la cota temporal del visitante, pues restringir sus orígenes a una fila sólo disminuye ese error. Por tanto existe la densidad natural relativa en cada F. Dividir (1) por el tamaño de la fila hasta X y hacer crecer X prueba el orden declarado.

En particular, ningún h prefijado sirve para dar un menor de la propia fila a todos sus miembros salvo el primero. La obstrucción ya aparece entre quienes sí reciben a un menor después. Los dos relojes pueden depender del entero para probar la [igualdad dentro de una familia](MAPA_FAMILIAS.md#tres-preguntas-diferentes). Sigue abierta la cuestión de eliminar cada excepción individual.

## Evidencia y formalización

El [censo](ventana_familias.py) certificó el cierre de todas las órbitas usadas para los positivos hasta 262144, incluidos 1 y 2. A h=18, excluidas las 96 cabeceras, quedaron 251890 de 262048 sin encuentro con el vecino anterior y 72967 sin encuentro con ningún menor de su fila. Se permite cualquier tiempo del visitante. Primero se registró el menor origen de cada sitio en orden ascendente. Después se contrastaron los descartes en orden descendente por el paso clásico abreviado. Los mínimos para 17860 son absolutos porque se revisaron todos los miembros de cada familia hasta encontrar un visitante. El visitante más rápido se obtuvo además por inversión desde el sitio. La [evidencia](evidencia_ventana_familias.txt) incluye las 96 filas y los tres recorridos de 7227. Es un control finito ajeno al valor de las constantes asintóticas.

[Lean](VentanaFamilias.lean) comprueba la protección del mínimo hasta el sitio, las dos restricciones de multiplicidad, la exclusión del descenso desde la última entrada pequeña y la conversión del mapa en una cota de tamaño. Las estimaciones de probabilidad, la construcción por congruencias y la cuenta asintótica tienen prueba escrita. Para reproducir, conservar los módulos del [mapa](MAPA_FAMILIAS.md#reproducción) en LEAN_PATH.

```sh
python3 -B ventana_familias.py --hasta 262144 --plazo 18 --tope 600
lean VentanaFamilias.lean
```
