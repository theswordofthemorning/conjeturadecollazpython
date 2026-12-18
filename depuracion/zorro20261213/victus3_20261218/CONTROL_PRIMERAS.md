# Controles de las primeras visitas en el mapa de impares

18 de diciembre de 2026 · [Peso](PRIMERAS.md) · [Límites](DESFASE_IMPAR.md) · [Primera fecha](FECHA_IMPAR.md)

## Diez padres en dos plazos

Reloj de S en los impares positivos. Para n=a+589824t, medir desde d=1 en y=S^(d+1)n. Se comparan tres primeras fechas d, en este orden,

* L cuando un m menor visita y en 0 a 3d+1 pasos de S.
* C cuando lo hace en 0 a d+1 pasos.
* B cuando y<n.

Se tiene L≤C≤B. Se eligió el primer plazo por la transferencia del [desfase](DESFASE_IMPAR.md#1-el-paso-del-mínimo-local-a-la-marca). Se admite la fecha cero para el visitante en ambos ensayos. Los valores de d indexan el corte, no el primer sitio real de reunión de cada pareja.

Se probaron t=0,…,127 en cada uno de los [diez padres](../DIEZ_PADRES.md). En los 1280 casos el máximo B fue 93. La [tabla](evidencia/primeras.txt) incluye los pendientes y los máximos por padre. Hubo 322 casos con L<C, 288 con C<B y 532 con L<B. En el piloto fueron 30, 26 y 52 respectivamente. Las dos mejoras pueden solaparse.

El [barrido hacia delante](control/primeras.cpp) registra los mínimos exactos en ambos plazos. Recorre los posibles impares menores en orden ascendente. Cuando un camino cae por debajo de su origen, desde ese sitio ya se probó la cola completa con presupuesto al menos igual. Es seguro detenerse. También se detiene al volver al origen. Comprueba el rango de las operaciones de 64 bits. El [segundo control](control/primeras.py) reproduce ambas visitas, las primeras fechas y la monotonía. En las diez bases, hasta d=4, repite la minimización por inversión. Con l pasos impares disponibles desde v<n se exige 2^l(y+1)≤3^l n, pues Sx+1≤3(x+1)/2.

Para el piloto y t=76 se obtiene (L,C,B)=(2,39,39). Con n=45039007 se tiene S³ n=S⁷(35586375)=152006651. La reunión ya era posible en el origen. La identidad

    T⁶(2031943+4194304u) = 212383+589824(4+9u)

da u=8. El mismo hecho para n≡10 módulo 81 está en [Sitios de unión](../../revision20261210/SITIOS_DE_UNION.md) y en [Dos destinos](../DOS_DESTINOS.md). Equivale a la [primera fila piloto](evidencia/testigos24.csv) después de prolongar 16 pasos. [SitioCero.lean](lean/SitioCero.lean) verifica la fórmula en la coordenada del padre y, en los 1360 restos a≡1 mod 9, la condición t≡4+5⌊a/9⌋ mod 9. Esta regla explica 141 de las 322 mejoras. Es una redistribución de plazos en una subfamilia ya contada.

## Máximos globales con errores de redondeo acotados

El segundo control usa B=80 bits de fracción para encerrar W_d de [Primeras](PRIMERAS.md#el-cálculo-con-trits). Se obtiene el límite inferior entero redondeando hacia abajo en

    W_d(z) = (W_d(2z)+3·1_{z≡2 mod 3} W_{d−1}((2z−1)/3))/2.

El segundo término sólo se evalúa cuando es integral. La igualdad resulta de separar la brecha uno y bajar en uno las demás. La primera cifra y la escala dan W_d≤2^d por inducción. En cada nivel se recorre la única órbita de la división por dos en las unidades módulo 3^d. El error de iniciar en cero tras B+d+4 pasos es a lo sumo 1/16 en unidades del último bit. Los redondeos propios suman a lo sumo 2 y sólo uno de cada dos pasos usa el nivel anterior. La suma de sus coeficientes es a lo sumo (3/2)/(1−1/4)=2. Sirve por tanto E_d=3+2E_{d−1}=3(2^d−1) en esas unidades. Hasta cinco cifras se compara cada resto con la suma independiente por clases de brecha y serie geométrica exacta en fracciones.

Para d≤14 sólo 1 puede volver en d o menos pasos. En efecto, si el mínimo del ciclo fuera ≥256, su vuelta de p≤14 pasos tendría total de divisiones s con 3^p<2^s≤(3+1/256)^p. Por comparación entera el intervalo no contiene potencias de dos. Se recorren los mínimos impares menores de 256. En z=1 se usa U_d(1)=W_d(1)−(3/4)W_{d−1}(1). En los demás z se usa W_d(z)/z. Para maximizar cada signo de U_d−U_{d−1} en todas las unidades basta el menor representante impar de cada resto módulo 3^d y, para el resto 1, también 1+2·3^d. Se verifican márgenes de separación frente al segundo valor. Los intervalos de la tabla están en unidades de 10⁻¹⁵. Se evalúa aparte el peso de las posiciones del piloto aún aceptadas, en z=S n.

**Entre d=6 y 14 el máximo positivo global se alcanza en S^d 27.** En d=8,…,14 el máximo de signo contrario está en S^(d−1)27. El 27 llega a 1. Estos máximos de diferencias sin filtro muestran que el traslado a lo largo de una misma órbita se puede observar antes de que termine. Para detectar una fuga cuenta el límite, no la existencia de una marcha finita.

## Alcance de la comprobación formal

Con `bash comprobar.sh primeras` se generan de nuevo las dos tablas de Lean, los controles y los [axiomas](evidencia/axiomas_primeras.txt). Se usan el núcleo de Lean 4.32.2, enteros y fracciones. Las pruebas del peso y de los límites son escritas. Los [seis lemas de primeras visitas](lean/Primeras.lean) no certifican los insumos de densidad ni la convergencia. La primera fecha y sus progresiones sí tienen la [comprobación de todas las familias](FECHA_IMPAR.md).
