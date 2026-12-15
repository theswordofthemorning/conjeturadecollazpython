# Gatas y Ratón · Margen de los dos cortes

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Retorno](RETORNO_ESTRECHO.md) · [Visitas y pares](PAREJAS_LOCALES.md) · [SQLite](VARIACIONES.md)

**El margen ya calculado en dos longitudes basta para exigir la aproximación de g=2374 en todo fallo de la transferencia.** El primer L que deja abierto esta cota pasa de 275985 a 276095. Esta cota dejaba preguntas en g=2373. El [enlace por estado](ENLACE_CORTES.md) eleva el mínimo a 276214 y cubre también esa escala.

## Alcance

Para n entero positivo, T divide los pares por dos y toma (3x+1)/2 en impares, continuando tras 1. Sean xⱼ=Tʲn e yⱼ=Tʲ(n+1). Exigir xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n en 0≤j≤H y fusión en H con igual número de entradas impares en [0,H). Sea i la primera fecha con T(u)=xᵢ para algún 0<u<n. Con r=n mod 2ⁱ tomar L mínimo con r≤1024·2ᴸ.

Si falta [el certificado F(1,i)](RETORNO_ESTRECHO.md#pregunta-en-un-origen-fijo), entonces **L≥276095 y r>2^276104**. Además existen enteros a≥0 y 2^65536<q≤i con

    0 < q log 2 − a log 3 < 1/(2048·(q+1)^α),   α=190657/59343.

Los logaritmos son naturales. También sirven 6101/1899 y 3813/1187, ligeramente menores. Esto es una condición necesaria para un fallo y sigue pendiente excluir esas aproximaciones.

## Conservar el margen de cada corte

Usar la [codificación antes de uno](RETORNO_ESTRECHO.md#contar-las-ventanas) con franja de anchura relativa 1/22000. El número N(l) de códigos realizados a longitud l está acotado por 2^(s(l)+16) donde s(l)=⌊23735l/100000⌋. Para c=125743 y d=126797 la [evidencia entera previa](evidencia_retorno_estrecho.txt) da respectivamente a lo sumo 29831 y 30082 cifras binarias. Como s(c)=29845 y s(d)=30095,

    2¹⁴ N(c) ≤ 2^s(c),       2¹⁴ N(d) ≤ 2·2^s(d).

Los códigos con realización satisfacen N(l)≤N(c)N(l−c)+N(d)N(l−d) para l>d. Para todo k≥0 y l>kd se deduce

    2^(14k) N(l) ≤ 3ᵏ · 2^(s(l)+16).                                        (1)

Para k=0 es la cota anterior. En el paso de k a k+1 los dos restos superan kd. Se aplica (1) a cada uno y se usa s(a)+s(l−a)≤s(l). La rama corta aporta una unidad y la larga dos. Si se usara el menor margen en ambas se obtendría 4ᵏ en el lado derecho.

## Dos rondas bastan

Ya se tiene L≥275985. Caben dos rondas porque 2d=253594. Por (1), 4096 N(L)≤9·2^s(L). De la [cota del retorno](RETORNO_ESTRECHO.md#consecuencia-para-la-transferencia) tomar

    q+1 ≤ K = 25781 N(L)+L+22 ≤ 2^(s(L)+6).

En efecto L+22≤2^s(L) en este intervalo y 25781·9+4096≤4096·64. Para mantener la misma interfaz que en el argumento anterior se usa el cupo de códigos realizados. La separación hasta q=2^65536 ya probada da q>2^65536. Por tanto s(L)≥65531. El último L con s(L)≤65530 es 276094. Como r>512·2ᴸ sale la cota anunciada.

Para L≥275985 se tiene

    s(L)+6 ≤ 59343L/250000 < 1899L/8000 < 2374L/10000.

Así (q+1)^(1+α)≤2ᴸ para el exponente de la ficha. La [comparación de la brecha](RETORNO_ESTRECHO.md#cuánto-se-tendrían-que-acercar-las-potencias) con G=⌈1/(q log 2−a log 3)⌉ da el resultado.

Para g=2373 también hay una exclusión por tamaño. Si L>7d=887579, tomar k=⌊(L−1)/d⌋≥7. Como L≤(k+1)d y L≥275985, se tiene L+22≤2^(s(L)+16−14k). Basta usar L+22≤2^⌊L/10⌋ y 14k≤14L/d. Luego

    K ≤ 25782·4ᵏ·2^(s(L)+16−14k) ≤ 2^(s(L)+31−12k).
    5L/100000 ≤ 5(k+1)d/100000 ≤ 12k−31.

Por tanto q+1≤2^⌊2373L/10000⌋. En consecuencia, la [restricción de pares](PAREJAS_LOCALES.md#restricción-para-un-solo-tramo) para g=2373 sólo necesita examinar 276095≤L≤887579. Hay también longitudes interiores donde basta el cupo.

## Tabla A/B/C/D de Fase 3

En `abc_margen_cortes` se usa un voto por longitud. Se comprobó en [afirmaciones.db](../../afirmaciones.db) que el primer hueco del cruce de 65536 en `abc_alcance_retorno` es 275985. Se fija ahora la misma lista de **850 longitudes** en todos los cortes. Están todos los L de 275985 a 276100, los múltiplos de 1000 de 277000 a 1000000 y los dos lados kd y kd+1 para k entre 3 y 7.

El corte permite hasta k rondas, desde cero. Se toman t=min(k,⌊(L−1)/d⌋). El índice 65536 pide K≤2^65536. Los demás índices b piden K≤2^⌊bL/1000000⌋. La primera regla da a las dos ramas el margen de 13 y la segunda conserva 14 y 13. Se usan respectivamente h=4 y h=3 en

    K ≤ 25782 hᵗ · 2^(s(L)+16−14t).

Para t=0 ambas cobran 31 bits sobre s(L), pues 25782<2¹⁵. Esta mejora común de un bit sobre los 32 anteriores explica las cinco longitudes cubiertas de partida para el índice 65536. A y B miden la primera regla al inicio y al final. C y D miden la unión, igual a la segunda regla en esta serie. Las preguntas restantes son N−C y N−D.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|65536|1|850|5|55|5|55|845|795|
|65536|2|850|5|106|5|110|845|740|
|65536|3|850|5|106|5|110|845|740|
|65536|4|850|5|106|5|110|845|740|
|65536|5|850|5|106|5|110|845|740|
|65536|6|850|5|106|5|110|845|740|
|65536|7|850|5|106|5|110|845|740|
|237300|1|850|0|0|0|0|850|850|
|237300|2|850|0|0|0|0|850|850|
|237300|3|850|0|0|0|0|850|850|
|237300|4|850|0|0|0|0|850|850|
|237300|5|850|0|0|0|2|850|848|
|237300|6|850|0|71|0|113|850|737|
|237300|7|850|0|185|0|227|850|623|
|237372|1|850|0|160|0|160|850|690|
|237372|2|850|0|723|0|850|850|0|
|237372|3|850|0|723|0|850|850|0|
|237372|4|850|0|723|0|850|850|0|
|237372|5|850|0|723|0|850|850|0|
|237372|6|850|0|723|0|850|850|0|
|237372|7|850|0|723|0|850|850|0|
|237375|1|850|0|266|0|266|850|584|
|237375|2|850|0|839|0|850|850|0|
|237375|3|850|0|839|0|850|850|0|
|237375|4|850|0|839|0|850|850|0|
|237375|5|850|0|839|0|850|850|0|
|237375|6|850|0|839|0|850|850|0|
|237375|7|850|0|839|0|850|850|0|
|237400|1|850|398|642|398|642|452|208|
|237400|2|850|398|850|398|850|452|0|
|237400|3|850|398|850|398|850|452|0|
|237400|4|850|398|850|398|850|452|0|
|237400|5|850|398|850|398|850|452|0|
|237400|6|850|398|850|398|850|452|0|
|237400|7|850|398|850|398|850|452|0|

Para el índice 65536 y dos rondas, la última longitud cubierta por ambas reglas es 276090. Sólo la regla que distingue los márgenes cubre de 276091 a 276094. El primer voto que ambas dejan pendiente es 276095.

Para 237372 y dos rondas, usar ambos márgenes resuelve las 127 preguntas que aún quedaban al uniformarlos. Para 237300 a siete rondas, la diferencia es de 42 y quedan 623 en la rejilla. Los conteos de la rejilla se distinguen de las cotas para todo L.

## Evidencia

[MargenCortes](MargenCortes.lean) verifica la inducción de (1), el paso de dos rondas al límite de K, el nuevo mínimo, las comparaciones de exponentes y la eliminación de la frecuencia en g=2373. El teorema `necesario` enlaza la falta del certificado con la cota de r y la desigualdad de potencias para q. Mantiene como premisas el cupo de códigos, los recuentos, la recurrencia y la separación finita. El teorema `sieteCortes` verifica también el límite para g=2373 con k≥7 bajo las dos desigualdades que fijan la ronda. La conclusión logarítmica sigue como prueba escrita. Lean 4.32.2 y `#print axioms` sin `sorryAx`.

El [control](control_margen_cortes.py) recupera los márgenes de la evidencia previa y comprueba los 2189 votos antiguos. El [contraste](verificar_margen_cortes.py) suma por número de ramas largas con multiplicidades binomiales. Verifica los 34000 votos del [lote](margen_cortes_20261214.jsonl) y los bordes. Los [resultados](evidencia_margen_cortes.txt) se reproducen con

```sh
python3 -B control_margen_cortes.py
python3 -B verificar_margen_cortes.py
```

El contraste admite `--lote` antes de regenerar la base.
