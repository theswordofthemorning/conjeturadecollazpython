# Cuatro franjas en P y veintidós clases retiradas

[Cuatro puentes](CUATRO_PUENTES.md) · [Reducción en Lean](FranjaVeinte.lean) · [Plazos en Lean](BarreraFranja.lean) · [Control](control_franja.py) · [Evidencia](evidencia_franja_veinte.txt)

## Resultado

Trabajamos con los enteros positivos. T divide entre dos al par y envía el impar a (3x+1)/2. Escribimos x∼y si Tⁱ(x)=Tʲ(y) para algunos i,j≥0 independientes. El primer salto exige x∼R(x) con R(x)=9x+2. Un acierto admite cualquiera de Rᵈ con 1≤d≤7. En P están todos los x≡20 módulo 27.

Para Y_b(t)=27·2^54 t−b, t entero positivo, las siguientes tres condiciones son equivalentes.

1. Hay primer salto en cada Y_b(t) de las cuatro filas de abajo cuando 2^f no divide a t.
2. Hay primer salto en todos los Y_b(t) de esas filas.
3. Para cada t se conectan las quince familias de los [cuatro puentes](CUATRO_PUENTES.md#la-igualdad-en-las-quince-familias) a 3^32 t−1 desde los exponentes indicados allí.

La primera condición retiene 16 alturas exactas de x+b sumadas entre las cuatro filas. Cada altura deja infinitos enteros.

| b | p | h | q | f | g | Alturas retenidas |
|---:|---:|---:|---:|---:|---:|:---|
|4894|43|1|36|1|1|54|
|16180|32|1|36|1|1|54|
|628|46|7|34|3|2|54 a 56|
|88|50|61|37|11|7|54 a 64|

**Criterio global.** Collatz equivale a exigir un acierto en cada x de P tras retirar simultáneamente las siguientes clases.

- Los x con 2^68 divisor de x+h para alguno de los dieciocho valores h de la lista 1, 5, 7, 10, 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34, 316, 472, 16.
- Los x con 2^(54+f) divisor de x+b para alguna fila. Los umbrales son 55, 55, 57 y 65.

Es una equivalencia. Los aciertos que permanecen siguen pendientes. La reducción de las cuatro progresiones por sí sola no prueba Collatz.

## Cómo se retiran las colas

Pongamos S(h,p,t)=3^p t−h. Al cabo de 54 pasos desde Y_b(t) y R(Y_b(t)) las posiciones son S(1,p,t) y S(h,q,t). Para el ciclo de −h el período es f y el número de pasos impares por período es g. Así, para t=2^f s, avanzar f pasos más da

    S(1,p+f,s)  y  S(h,q+g,s).

El parámetro 3^g s en la misma fila da S(1,p+g,s) y la misma segunda posición al paso 54. En las dos primeras filas f=g y el encuentro se traslada directamente. Por inducción en la potencia de dos que divide a t se recuperan ambas filas completas. Sus enlaces de cuatro y siete exponentes en la fase −1 dan [eje_dos](CuatroPuentes.lean) desde el exponente 32. Por tanto en las dos últimas filas se reúnen también S(1,p+f,s) y S(1,p+g,s). La misma inducción termina porque ν₂(3^g s)=ν₂(t)−f, aunque el representante pueda crecer. Esto demuestra [franja](FranjaVeinte.lean).

Sea V′ el conjunto de Rⁱ(Y_b(t)) para 0≤i<2^48 y los parámetros retenidos de la primera condición. Si todos sus miembros tienen acierto, [par_tres](RetiroSiete.lean) da el primer salto en cada origen retenido. Se recuperan entonces los cuatro puentes. El límite sobre i cuenta aplicaciones de R y deja libres los dos relojes de T.

La ventana V′ está dentro de V, que ya evita las dieciocho clases. Para que una posición de la fila b entre en la cola de otra fila a haría falta

    9^i(4b−1) ≡ 4a−1   módulo 2^56.

Las doce parejas distintas se excluyen como en [la separación anterior](CUATRO_PUENTES.md#por-qué-no-hay-circularidad). Para a=b, el orden de 9 módulo 2^51 fuerza i=0, donde el parámetro ya satisface la restricción de la franja.

En sentido inverso, si x está en una de las cuatro colas, 27 divide a x+b por pertenecer x a P y ser b≡7 módulo 27. También 2^54 divide a x+b. Al ser coprimos ambos divisores, x=Y_b(t) para un entero positivo t. Así se recupera su primer salto. Para las dieciocho clases se usa la tabla de altura 68. Esto prueba [veintidos](FranjaVeinte.lean). El teorema general del mismo archivo conserva V′ y, fuera de V′, sólo exige acierto si x no está en las cuatro colas ni tiene un certificado de prefijo `Cubre`.

## Una altura fija esconde otra imitación

La familia 27·2^A−88 sale del criterio para A≥65. El problema de los plazos persiste. Para n≥1 sean

    H=3·2^54+4894,    D=27·2^78+3,    A=54+6n,    x=2^A D−H.

Se tiene x=Y_4894(t) con t=(2^(6n)D−3)/27 entero positivo impar. En efecto, t vale 64·2^78+7 para n=1 y cambia a 64t+7 en la vuelta siguiente. Por tanto ν₂(x+4894)=54 mientras ν₂(x+H)=A. Este x pertenece a V′ y queda fuera de las veintidós clases retiradas.

**Para cada d entre 1 y 7, todo encuentro requiere que al menos uno de los dos relojes supere A.** Para verlo, extendemos T a los enteros. En el paso 441, −H está en el ciclo de −17 y los siete Rᵈ(−H) están en el de −5. Los ciclos son disjuntos y cerrados. Ni siquiera a tiempos distintos pueden coincidir dos posiciones negativas de lados opuestos, pues desde una igualdad bastaría avanzar otros 441 pasos. Las ocho trayectorias tienen magnitudes menores que 2^78 hasta ese paso y para siempre.

Hasta el paso A las trayectorias positivas imitan las paridades de las negativas. La diferencia en el paso i es 2^(A−i)·3^s·D, con s el número de impares más 2d en el lado del candidato. Una igualdad positiva obligaría a una congruencia entre las posiciones negativas módulo D. Sus magnitudes son menores que D y tienen el mismo signo, luego serían iguales. Contradicción. [prefijo_largo y persiste_corta](BarreraFranja.lean) cubren hasta el último paso de la imitación inclusive.

## Verificación

El [control entero](control_franja.py) contrasta las transferencias, reconstruye los doce índices entre filas y calcula las órbitas negativas con signo. Para las seis vueltas de la evidencia compara los conjuntos de posiciones hasta A, permitiendo relojes distintos. [comprobar_ocho.sh](comprobar_ocho.sh) recompila y coteja las salidas. Para la llegada a 1 en la cola de −88 véase la [prueba de Mersenne](PRUEBA_MERSENNE.md).
