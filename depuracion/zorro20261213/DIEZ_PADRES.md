# Diez padres de la copa

## C274. Objetivo y criterio fijados antes de ampliar las reglas

Parto de los 6800 restos originales de [Quince menos](QUINCE_MENOS.md).
Cada padre es el conjunto de todos los positivos n = r + 589824 t,
con t entero no negativo. T divide por dos si el argumento es par y
aplica (3n+1)/2 si es impar. El reloj cuenta aplicaciones de T.

Tomo los diez con menor cantidad pendiente k(3^14−a−b−c) en
[la tabla de tres sitios](padres_tres_20261215.txt), desempatando por r.
El orden queda fijado en 212383, 68347, 142075, 355483, 429211, 119899,
188443, 193627, 424603 y 325567. La selección favorece a un tipo concreto
de padre y no sirve para estimar tiempos en una muestra aleatoria.

Sólo retiro un padre si para **todo** t pruebo la existencia de un entero
positivo m < n y enteros i,j no negativos con T^i(n) = T^j(m). Basta para
descartarlo como mínimo contraejemplo y usar inducción fuerte. Afirmar que
todos sus miembros llegan a 1 exige además resolver los destinos.
Registraré aparte el coste de descubrir y comprobar un certificado entero,
el coste de evaluar reglas parciales y la fracción pendiente en cada padre.
Cada porcentaje se refiere al parámetro t dentro de ese padre.

## B265. Una misma coordenada en diez padres

Los diez tienen peso 11 y T¹⁶(r) ≡ 2 (mod 3). Escribir

    X = T¹⁶(n) = 3q−1,    q = q₀+3¹²t,    27q < 25n.

Basta comprobar la desigualdad en t=0 y comparar 27·3¹² con
25·589824. El traslado de las 16 paridades da la igualdad. En todo el
universo de 589824 restos hay 583024 con la reducción exterior de
[Quince menos](QUINCE_MENOS.md). De los 6800 que quedan, los 1570 que
tienen ese peso y resto de X cumplen la misma comparación, incluidos 47
de los primeros cien del orden fijado. Estos conteos son por inspección
de los representantes. Para los diez la identidad y la desigualdad
también están en [Lean](DiezPadres.lean).

En la variable q basta reunir 3q−1 con cualquier positivo b que cumpla
25b ≤ 27q. Es suficiente por el orden y por la transitividad con el paso
16. Para q positivo en una clase i módulo 2¹⁴, su primer término es i o
bien 2¹⁴ si i=0. Escribirlo q* y prolongar por 2¹⁴v, v≥0. Desde 3q−1
avanzar 14 pasos hasta Y y formar L=⌊Y/3⌋, D=3Y+(Y mod 3). En cada sitio
y+3ᵉv invertir T. Tras j inversas con u impares, una visita es
b+Bv, B=2ʲ3^(e−u), b>0. Marcar si 25b<27q* y 25B≤27·2¹⁴. Todo
testigo obtenido se vuelve a recorrer hacia delante, comprobando ambas
coordenadas. Las inversiones adicionales sólo son necesarias mientras
j+e−u ≤ ⌊log₂(27·2¹⁴/25)⌋ porque j aumenta en uno por paso y e−u
baja a lo sumo en uno. Para la segunda pasada dentro de cada padre se
sustituyen los dos límites por n mínimo de la rama y 589824·2¹⁴.
Se comparan las mismas 16384 posiciones i. La inversibilidad de 3¹²
módulo 2¹⁴ identifica una posición con una sola clase de t.

Una visita a Y basta. Para los dos lados usar la
[alternancia de las tres cimas](TresCimas.lean). Con un solo lado se
conserva una mitad en densidad natural, incluso al fijar cualquier resto
ternario adicional de n. En efecto, Y varía entonces con paso impar.
Si Y≡1 módulo 3, en el siguiente paso coincide con L cuando Y es par y
con D cuando Y es impar. Si Y≡2 módulo 3, expresar Y+1=2ˢu con u impar.
Tras s pasos, los tres valores más uno son 3ˢu/3, 3ˢu, 3·3ˢu.
Para 3ˢu ≡ 1 módulo 4 el centro coincide con el izquierdo dos pasos
después. Para 3ˢu ≡ 3 coincide con el derecho. Cada resto impar de u
módulo 4 junto con s fija una clase módulo 2^(s+2). La cola s≥S tiene
densidad 2^(−S), lo que justifica sumar y obtener 1/2 por lado.

## A264. Reparto y coste

La prueba compartida da 14633 centros, 3 parejas, 489 izquierdos solos,
1 derecho solo y 1258 sin testigo. Las tres parejas en q ≡ 3392, 6400,
11584 (mod 16384) están probadas en [Lean](DiezPadres.lean) para todos
los parámetros con las hipótesis anteriores. El recuento completo procede
del [control entero](control_diez_padres.py). Ocho de los diez perfiles
coinciden posición a posición con el común. Cambian 148 posiciones en
212383 y una en 325567. La fracción común es 14881/16384.

Se cruza con la [tabla de tres sitios](TRES_SITIOS.md) tomando el
complemento de la unión. Para cada posición i las cifras ternarias son
uniformes por coprimalidad. Con U=3¹⁴−a−b−c y A,I,D los números de
posiciones sin lados ni centro, con sólo izquierdo y con sólo derecho,
la densidad que queda sin certificar es

    U(2A+I+D)/(2·6¹⁴).

La unidad es densidad natural relativa en t. El factor 2 incorpora
la partición por lado, que puede necesitar arbitrariamente muchas
cifras binarias. Para 212383, A=1183, I=420, D=10. El alcance sube
del 92,06497109 % al 93,23587169 %. En los otros nueve queda entre
93,14113 % y 93,14894 %. El cruce usa los recuentos históricos de la
tabla. No se repitió el censo ternario.

[Medición de una corrida](evidencia_diez_padres.txt) con
`python3 -B control_diez_padres.py --reloj`. Una sola vez se emplearon
190 ms en buscar el perfil común y 122 ms en revisar sus testigos. Por
padre la parte propia empleó entre 518 y 1033 ms en buscar y entre
14 y 35 ms en comprobar los testigos. [Axiomas](evidencia_lean_diez_padres.txt)
de Lean 4.32.2 tras Salidas, PuenteFases, TresCimas, Conservacion y
Reinicios. La formalización cubre el traslado y tres hojas, no todo el
recuento. Se retiran cero padres. Sigue sin haber tiempo observado para un
cierre entero. El siguiente objetivo es [la igualdad de uno](IDENTIDAD_BASE.md).
