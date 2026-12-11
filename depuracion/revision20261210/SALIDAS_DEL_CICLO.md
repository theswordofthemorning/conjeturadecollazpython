# Vicuñas. La quinta salida cambia siete vecinos próximos por visitantes que se alejan

Prescríbanse b≥300 bloques impar–impar–par y **sólo cuatro** divisiones a continuación. El candidato tiene la forma m=8ᵇu−5>0 con 9ᵇu≡5 módulo 16. En las dos extensiones binarias, el primer encuentro equilibrado con un menor ocurre en J=3b+5, antes del descenso. La [ley de la primera visita absoluta](LIMITE_QUINTA_DIVISION.md) vale con los mismos porcentajes y los mismos tres restos ternarios en **cada extensión**. Que llegue antes algún menor se decide en los sitios hasta 3b+4 y tiene la misma densidad al fijar más bits.

* Si el quinto paso divide, los orígenes inferiores de igual reloj y peso son [los siete de distancias 13 a 35](QUINTA_DIVISION.md).
* Si es impar, en ese sitio llegan siempre m+5−2ᵇ y m+5−2^(b+1). **Ninguno de los 299996 vecinos inmediatamente inferiores visita ningún sitio hasta J, en densidad**, aunque pueda emplear cualquier reloj. Más generalmente, el menor desplazamiento equilibrado tiende a infinito con b. Hay un testigo a distancia ≤(m+5)^(1/3) en cada candidato.

Con el quinto paso impar arbitrariamente lejos, el mismo sitio puede ser por tanto la primera visita de cualquier menor y quedar fuera de todo radio fijo prefijado. Las dos opciones binarias tienen el mismo peso entre quienes reciben su primera visita en J. Las conclusiones con reloj arbitrario toman primero la densidad a b fijo.

## Todos los orígenes de la quinta salida impar

Escriba z=d+5 para el origen m−d. Tras los b bloques, el modelo negativo tiene magnitud v=F^(3b)(z), con F(x)=x/2 en pares y (3x−1)/2 en impares. Para la palabra del candidato 00001 el numerador 5·3−16 vale −1. Para una palabra final W de alumno, con ℓ impares y aditivo B, la igualdad de valor y peso exige y basta que 3^ℓv−B=−1 y que la cuenta anterior del alumno sea 2b+1−ℓ. Al enumerar las 32 palabras, los pares positivos (v,ℓ) son (5,1),(1,1),(3,2),(1,2),(2,2). En v=5, ℓ=1 la [unicidad de la fase cinco](RADIO_SUBLINEAL.md) excluye a todo z>5. Para v=2,3 y ℓ=2, la desigualdad de producto de la [quinta división](QUINTA_DIVISION.md) da z≤3·(15/14)·(20/7)·(49/50)ᵇ<6 desde b=30.

Queda precisamente v=1. Si F llega a 1, permanece allí sumando un impar por paso. Por tanto todos los desplazamientos equilibrados en esta extensión, desde b=30, son los z−5 con 5<z<m+5 que llegan a 1 en ≤3b pasos y acumulan **exactamente b o b+1 salidas pares hasta la primera llegada a 1**. Los dos testigos explícitos son potencias de dos. Ningún z fijo puede realizarlo para infinitos b: si llega a 1, el número de divisiones está fijado, y si no llega tampoco sirve. Esto prueba la divergencia del desplazamiento mínimo sin suponer que todas las órbitas negativas sean periódicas.

Para el umbral numérico, el [censo con hasta 300001](evidencia_limite_quinta.txt) clasificó todas las magnitudes impares del intervalo en ≤239 pasos. Para cualquier z par≤300001 se añaden a lo sumo 18 divisiones iniciales, pues 2¹⁹>300001. Hasta la llegada a 1 se usan así menos de 300 salidas pares. Los z que entran en otro ciclo tampoco sirven. Se excluyen los z≤300001, es decir, las distancias hasta 299996. Una cita anterior persistiría hasta J. Para ese número finito de desplazamientos se eliminan además los relojes y pesos distintos por el [lema de imagen pequeña](../revision20261209/RADIO_ANTES_DEL_DESCENSO.md#por-qué-basta-comparar-al-mismo-paso), cuya prueba se aplica a todo desplazamiento fijo.

## Criterio finito para cualquier continuación de k pasos

Sea C una palabra posterior a los b bloques. Para cualquier palabra W de k bits escriba s(W) para el número de impares y B(W) para el aditivo de 2ᵏTᵏ. Defina N(C)=5·3^s(C)−B(C). Para b≥60k+4, existe algún alumno inferior equilibrado a más tardar en 3b+k **si y sólo si** hay una palabra W de k bits y v∈{1,5,7,10} tales que

    3^s(W) v − B(W) = N(C).

Se exige además lo siguiente. Para v=1 se admiten todas las diferencias g=s(W)−s(C). Para v=5,7,10 se exige g>0, o g=0 con v=7 o 10. Todos los candidatos de la clase realizan el mismo resultado. Durante esos k pasos se conserva altura suficiente frente al primer descenso.

**Necesidad.** Al cancelar el coeficiente de u en los dos recorridos se obtiene v=F^(3b)(z), S_(3b)(−z)=2b−g. Una órbita que acaba fuera de {1,5,7,10} no pasó por 1 ni por el ciclo de 5. Sólo puede salir una vez del 3. El producto en las magnitudes da

    z ≤ (15/14) v(20/7)^g (49/50)ᵇ.

A su vez v(20/7)^g=(5·3^s(C)−B(C)+B(W))3^(−s(W))(20/7)^g≤6·3ᵏ. Aquí se usaron B(W)≤3ᵏ, (20/21)^s(W)≤1 y s(C)≤k. Las desigualdades 3(49/50)⁶⁰<1 y (90/14)(49/50)⁴<6 contradicen z≥6. Si v es cíclica, en la primera entrada ya coincide la fase con la órbita de v y el déficit de peso es g. El producto da z≤v(20/7)^g para los orígenes exteriores, y por tanto excluye g<0 y g=0 con v=5. Un origen ya cíclico vuelve a su propia fase y tiene g=0.

**Suficiencia.** Si v=1, elija z=2^(b+g). Tras b+g salidas pares hace sólo salidas impares y llega al estado y peso requeridos. Para v cíclica y g≥0 elija la primera fecha E en que el modelo de v suma g impares, y tome z=2ᴱFᴱ(v). Desde z se eliminan esos g impares usando primero E divisiones. Después se sigue al modelo de v hasta su regreso en 3b. E≤3g y la única construcción con z=5 sería v=5,g=0, ya excluida. Los orígenes m+5−z son positivos por el margen en b. La congruencia del numerador fuerza en cada rama la palabra W porque ésta determina un único resto inicial módulo 2ᵏ. Para la altura basta (9/8)ᵇ/2ᵏ>1.

| k tras la rampa | Clases de 2ᵏ alcanzadas desde el ciclo de 5 | Clases adicionales alcanzadas sólo desde la raíz 1 | Clases sin visita equilibrada |
|---:|---:|---:|---:|
| 4 | 1 | 0 | 15 |
| 5 | 5 | 1 | 26 |
| 8 | 83 | 25 | 148 |
| 12 | 1918 | 499 | 1679 |
| 18 | 155953 | 32334 | 73857 |

El [censo exacto de numeradores](salidas_del_ciclo.py) incluye cada clase una sola vez. En la segunda columna los desplazamientos de la construcción se acotan en términos de k, independientemente de b. En la tercera todos los desplazamientos tienden a infinito al crecer b para k fijo. El [cotejo por recorridos positivos independientes](cotejar_salidas_del_ciclo.py) vuelve a generar los orígenes y verifica el resultado entero, incluidas las clases sin visita a través de los modelos del criterio y los dos certificados lejanos del quinto paso. [Lean](VicunasSalidas.lean) comprueba con parámetros los dos encuentros lejanos y el margen del criterio general. [Resultados reproducibles](evidencia_salidas_ciclo.txt).
