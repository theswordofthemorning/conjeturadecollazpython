# Controles de alturas y grupos

18 de diciembre de 2026 · [Altura](ALTURAS.md) · [Cilindros](CILINDROS.md) · [Grupos](FRAGMENTOS.md)

Ejecutar `bash comprobar.sh local` en esta carpeta para reproducir también los controles de esta nota en un temporal.

## Récord de precio

El [cálculo de escalera](control/escalera.py) usa 1536 pasos y aritmética racional. Sea T₊ el primer cruce **estricto** de G>1 y Z=ln G en ese cruce. Cada letra I tiene probabilidad 3/4 en P★, 1/2 en P. Para cada palabra de cruce P★ exp(−Z)=P. Con H=1536, la probabilidad P★(T₊>H) se calcula exactamente y es ≤bᴴ, con b=483/500 que supera (1+√3)/(2√2). Se aplica Markov a G_H^(−1/2).

Para el numerador 1−E★ exp(−Z) se toma P(T₊>H), con posible exceso a lo sumo P★(T₊>H). Para el denominador E★Z se suman los cruces y se reserva ln(3/2) veces la masa faltante. Los logaritmos se encierran por la serie de 2 atanh((x−1)/(x+1)) y la cola geométrica. Se contrasta con E★Z=((3/4)ln 3−ln 2)E★T₊, que resulta de sumar los incrementos hasta la parada integrable. Desde H el coste en esperanza de tiempo es ≤bᴴ/(1−b).

Independientemente se calculan las probabilidades de mantenerse **estrictamente arriba** en todos los plazos. La convolución de las probabilidades de mantenerse arriba y abajo da uno, separando en la fecha del máximo e invirtiendo el orden temporal del prefijo. No se producen empates a fechas distintas porque tres y dos no tienen potencias positivas iguales. Se comprobaron ambas leyes en todos los plazos. Para dₐ, desde una altura Λ>1, la probabilidad de alguna caída de precio tras H está acotada por la suma de bⁱ para i>H. Aquí se conserva la condición de no haber caído en el prefijo de 16 letras de cada padre.

En la [salida](evidencia/escalera.txt) se obtienen, con redondeo hacia fuera,

    0,831837568522166247 ≤ c★ ≤ 0,831837568522166248,
    0,739589851938913483 ≤ dₐ ≤ 0,739589851938913484     con peso 11.

El piloto tiene peso 11. El segundo valor corresponde al descenso de precio. En la ley de reunión con un menor interviene pₐ, que puede ser menor y no se ha sustituido por dₐ.

## Palabras cortas

[Cilindros](control/cilindros.py) construye las 1023 palabras de largo 0 a 9 por paridades hacia delante desde sus representantes binarios. Calcula el numerador afín, el cilindro, los precios de todos los sufijos y el mejor precio con desempate por mayor desplazamiento. Se compara con una búsqueda desde cada uno de los 19683 enteros 3³⁶+z para 0≤z<3⁹, por pasos inversos legales, eligiendo la menor fuente física. El tamaño del representante también excluye retornos en los largos estudiados.

Se verifican los cruces ascendentes de 1, 3/2, 2 y 9/4, los descendentes de 1/2, 3/8 y 1/3 con al menos un impar, la separación de las unidades antes de la última I y una banda de precio final ≥1/2 con máximo ≤9/4. Para las palabras ganadoras de largo ≥4 se comprueba la [identidad de la fuente](FUENTE_GANADORA.md) con todos los competidores hasta 9, agrupando por fecha y resto de la fuente módulo 144. Se toman dos cifras ternarias adicionales. Los pesos de salida se comparan con la probabilidad inclinada de la palabra y la distribución uniforme de los restos de entrada. En la [tabla](evidencia/cilindros.txt) hay 108 pares de fecha y resto con masa positiva. El ensayo finito no exige que el ganador se mantenga tras aumentar el plazo.

## Trayectorias detenidas

[Fragmentos](control/fragmentos.py) forma E_N directamente, recorre hasta el primer sitio exterior o un ciclo y asigna los sitios de la ruta al valor de salida o al menor sitio del ciclo. Incluye el exterior en los candidatos visibles. Frente al [grafo por intersecciones](control/sitios.py) coinciden para cada índice la raíz y los dos mínimos, con y sin preimagen impar. Se cotejan también la inclusión del recorte y el presupuesto de sitios por lista. Se usaron [35 cortes](evidencia/fragmentos.txt), incluidos los largos 1 y 137 y G59 hasta N=8192. En este último, 593 índices salen después de la fecha 59 y 1333 no salen. Se encontraron 66 grupos pendientes de un voto. En ninguno de ellos el mínimo visible iguala al origen del piloto. Las cotas asintóticas no dan un umbral de aparición a N pequeño.

[Fragmentos.lean](lean/Fragmentos.lean) formaliza la existencia de la primera salida antes de un destino exterior, la llegada a esa salida desde todo candidato del componente, la etiqueta del mínimo cuando el destino está protegido, la raíz del piloto bajo el tramo cubierto y el número de índices forzados por una lista de unidades distintas. [Lean 4.32.2](evidencia/axiomas_fragmentos.txt) comprobó las cinco declaraciones con propext, Classical.choice y Quot.sound. Las cotas de probabilidad, los resultados analíticos externos, las aproximaciones por progresiones y los conteos de los programas quedan fuera de esa formalización.

## Última distancia y cifras adicionales

[SaltoTernario.lean](lean/SaltoTernario.lean) enumera composiciones positivas de una suma d en j partes, sin repeticiones, en el orden del último al primer hueco. Comprueba que la contribución final a B es 3ʲaᵈ al pasar a j+1 partes con ese total, usando para a el inverso de dos en el módulo de interés. Trasladar equivale a quitar la primera entrada de la lista invertida. Con ello `salto` comprueba (2) de [Cifras adicionales](TRITS_EXTRA.md#2-deshacer-un-salto-geométrico) después de multiplicar por 2ᵈ. En esta forma, cada composición pesa uno. El enunciado de conteo es válido para cualquier a. La pérdida en norma y los límites que usan la mezcla conjunta son escritos.

El [control entero](control/salto_ternario.py) contrasta el residuo obtenido por posiciones de impares con el de avanzar todos los representantes binarios impares, despejando el numerador a la llegada. Verifica la ecuación de conteo en cada residuo, con la palabra vacía y los relojes imposibles. La [tabla](evidencia/salto_ternario.txt) incluye 32768 palabras en cada precisión extra 0, 1, 3, 13 y 71 hasta d=15, y 256 pares de reloj y peso por precisión.

## Desfase de la rama lateral

En [RamaLateral.lean](lean/RamaLateral.lean) se multiplican d, 3ᵍ y la unidad por un denominador común q, suficiente también para el paso siguiente. Se obtienen D, a, q y los valores D′, a′. Con M=max(a,q), V=max(M,|D|), el potencial de [Rama lateral](RAMA_LATERAL.md#21-presupuesto-de-pasos-fuera-del-nivel-cero) es V/M. Se verifica V M′≤3 V′ M, que basta para la cota con 4 del argumento escrito. En los acuerdos del nivel cero con d entero no nulo se tiene |D|≥M y se comprueba el factor exacto necesario. En cualquier otro paso se permite un coste 6. Al encadenar las desigualdades se demuestra en `sincroniza` que 3ʷ≤2ⁱ6ʳ cuando se acaba con V=M, con w impares de origen en i pasos y r costes. La construcción probabilística y la espera en los niveles no nulos quedan fuera del núcleo.

Los [nueve informes de axiomas](evidencia/axiomas_entradas.txt) de estas dos unidades de Lean 4.32.2 sólo usan propext, Classical.choice y Quot.sound o subconjuntos de ellos.

## Bordes físicos de una cuenta de votos

En [Intervalos](control/intervalos.py) se construye el recorte por recorridos directos. Se compara en cada primera salida el número de índices de largo ≤10 y peso ≤6 con el de las inversiones. Las segundas se calculan sin descartar al cruzar el borde, aplicando al final el orden de los umbrales de [Intervalo de grupos](INTERVALO_GRUPOS.md#4-intervalo-físico-a-fecha-y-restos-fijados). Se contrastan también el tamaño obtenido y el entero siguiente como umbrales de grupo.

La [salida](evidencia/intervalos.txt) incluye 20 redes de 129 índices. Se ensayaron las pendientes 3, 9, 27 y 1594323 y los recortes hasta 0, 1, 3, 6 y 9. Hubo 68 sitios exactamente en el límite de admisión, 15 igualdades al admitir un voto y 12402 inversiones excluidas por los umbrales. Este control pequeño permite agotar las inversiones. La descomposición por primeras salidas a la longitud completa de G59 se ensayó por separado en el apartado de trayectorias detenidas.
