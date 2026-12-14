# Camaleonas · Imitaciones de los fantasmas

[Ratón](RATON.md) · [Tritonas](TRITONAS.md) · [Murciélagas](MURCIELAGAS.md)

Usamos T(x)=x/2 para x par y (3x+1)/2 para x impar, también en los enteros negativos. Una imitación de longitud j copia las paridades de las entradas 0,…,j−1. Se puede comenzar en cualquiera de las quince fases de los ciclos de −1, −5 y −17 de [la casa](../casa20261004/LEEME.md). Se cuenta cada bloque no vacío, incluido el primero. Los enunciados son deterministas.

**El 27 llega a 1 en 70 pasos de T y necesita al menos 17 tramos de imitación para cubrirlos.** Se admiten cambios antes de que termine la copia actual. El [control](control_cambios_fantasma.py) ensaya todos los finales por programación dinámica y la [salida](evidencia_cambios_fantasma.txt) exhibe una cobertura de 17. En este ejemplo el reloj se corta en la primera visita a 1. Para las cotas generales se sigue iterando.

Con esos mismos 70 pasos y 41 entradas impares hay otros orígenes que requieren sólo tres tramos. La [cuenta exacta por pesos](CUENTA_CAMALEONAS.md) explica la diferencia. Además, **si j>0 pasos acaban en un valor menor o igual al inicial, hacen falta más de j/352 tramos**. El entero 352 es óptimo incluso en primeras bajadas.

El [intervalo completo](ESPECTRO_CAMALEONAS.md) para 70 pasos y 41 impares va de 3 a 31. Lean certifica el intervalo y los 17 tramos del 27. El lector de 29 estados sigue todas las fases compatibles y cobra un tramo cuando necesita empezar de nuevo.

El [primer experimento de la fase 3](../zorro20261213/QUINTA_SALIDA.md) mide qué cifras se vuelven relevantes para el descenso y la visita tras las vueltas de −5.

## La unión de dos tramos

Si x copia n entradas de −a y luego m de −b, llamamos −f al final de la primera referencia. [La unión de los dos tramos](abc/UNIONES_CAMALEONAS.md) exige 2^((1−δ)(n+m))≤Kδ(x+a)máx(1,|b−f|) para cada δ>0. Lean verifica esta desigualdad con abc y también la versión con un hueco entre las copias. Para las quince fases y un origen fijo, la agrupación por parejas da en el límite al menos 4,3425 ln N tramos para cubrir N entradas. La constante Kδ no está calculada.

## Cuánto se puede reutilizar

El [balance de alturas](cadenas/ENTRADAS_CAMALEONAS.md) cuenta una sola vez lo que una pieza recibe de las anteriores. Para 0<x<2^B y n valores distintos, si en a lo sumo 2W piezas se reutiliza la mitad o más del peso total W, los impares pesan al menos 0,697W−4. Lean comprueba esta desigualdad con pesos 1/(B+t). Si eso ocurre para infinitas longitudes en una órbita inyectiva fija, hay prefijos arbitrariamente largos con más del 81,01 % de impares sin pesos. Esta segunda deducción es escrita.

Al escribir sólo el primer período de cada pieza, los símbolos reutilizados tienen [peso R con R²≤2mE](cadenas/REPETICIONES_CAMALEONAS.md). Se cuentan m piezas sin retorno, cada índice t pesa 1/(B+t) y E suma ⌊log₂ x_t⌋/(B+t)². Lean verifica la cota elemental. El factor 2 es óptimo para B libre. En los 70 pasos del 27 con B=5, el máximo reutilizable pesa el 53,83 % del total.

Para [períodos variables](cadenas/REPETICIONES_CAMALEONAS.md#sin-fijar-el-período-máximo-al-empezar) de hasta H, la cantidad de piezas supera cualquier múltiplo de ln(n/(B+H)) al crecer n/(B+H). Se emplea PrecioFijo, demostrado por escrito con Schlickewei. Con Rhin, en [cualquier fase de una vuelta](cadenas/REPETICIONES_CAMALEONAS.md#una-vuelta-cortada-en-cualquier-fase) de período mínimo n que evita 1, se obtiene lo mismo con ln(n/H) cuando n/H tiende a infinito.

## Dónde pueden agruparse los tropiezos

**[El coste de los huecos](cadenas/HUECOS_CAMALEONAS.md).** En n+33 entradas desde un positivo de hasta B bits, una ventana de 34 es incompatible si no copia ninguna de las quince fases. Para r fijo, si r intervalos tocan todas las ventanas incompatibles, el límite inferior de la fracción cubierta por su unión en las primeras n posiciones es al menos log₃ 2, aproximadamente 63,09 %, cuando n/(B+1) tiende a infinito. Mejora el [1/33 anterior](cadenas/INTERVALOS_CAMALEONAS.md). La fracción mide los sitios de los intervalos, que pueden incluir entradas sin error.

Si cada entrada t pesa 1/(B+33+t) y W es el peso total, la misma fracción mínima vale para el peso cubierto cuando r≤M W con M fijo y W crece hacia infinito. Hay un [criterio por posición y longitud](cadenas/HUECOS_CAMALEONAS.md#un-criterio-con-las-posiciones-y-longitudes) para intervalos de tamaños dispares. La prueba usa Schlickewei por escrito. Lean verifica las deducciones desde PrecioFijo. No se calcula el umbral.

Para [intervalos de un mismo ancho L](cadenas/INTERVALOS_CAMALEONAS.md#contar-intervalos-del-mismo-ancho), la cantidad necesaria supera cualquier múltiplo de ln(n/(B+L)) al crecer ese cociente. También hay una versión para cualquier par de positivos y, con Rhin, para los giros propios. Las constantes no se calculan.

## Cadenas que aún no bajan

**Con Evertse, el mínimo de tramos supera finalmente cualquier múltiplo de ln j para cada x fijo.** Se usa una [agrupación de tamaño fijo](cadenas/GRUPOS_CAMALEONAS.md) que permite recorrer una cadena de longitud arbitraria. El umbral depende de una constante no calculada. En una trayectoria inyectiva, la misma conclusión vale para las discrepancias entre dos fases a distancia fija.

La [duración con cualquier número de tramos](cadenas/CADENAS_CAMALEONAS.md) da j≤(7R^⌊m/2⌋−6)(log₂(x+136)+14), con R=2(log₂ 3)²/3. Para un origen fijo, m debe crecer al menos logarítmicamente en j. Desde un positivo de hasta 1000 bits, un millón de pasos exige al menos 20 tramos, 34 sin −1 y 213 si sólo se usa −17. Lean comprueba las desigualdades sin premisas externas, incluso después de llegar a 1. Subsiste la posibilidad de encadenar copias indefinidamente si hay suficientes cambios.

## Comparar dos fases de un ciclo

**[Dos órbitas con orígenes variables](cadenas/SUBESPACIOS_CAMALEONAS.md).** Si ambos positivos caben en B bits y siguen distintos tras N pasos, el número de diferencias de paridad dividido por ln(N/B) tiende a infinito cuando N/B tiende a infinito. Para ciclos positivos de período mínimo n que evitan 1 se añade Rhin. El mínimo de las distancias de todos los giros propios crece más deprisa que ln n. Se usa el teorema de Schlickewei por escrito. Lean comprueba la deducción con las premisas declaradas. Los umbrales quedan sin calcular.

Los [patrones de período variable](cadenas/SUBESPACIOS_CAMALEONAS.md#patrones-de-período-variable) permiten elegir la mejor palabra después de observar la órbita. Si N/(B+h) tiende a infinito, el número de errores frente a una palabra de período h supera cualquier múltiplo de ln(N/(B+h)), salvo coincidencia periódica desde la mitad del prefijo. Una palabra con 3^q≥2^h para q impares por vuelta excluye esa excepción. Esto incluye los tres fantasmas.

**La [comparación de tres tramos](cadenas/DOBLES_CAMALEONAS.md) funciona para dos recorridos cualesquiera que sigan distintos.** Si ambos orígenes caben en B bits y se observan s discrepancias en N pasos, entonces N+P≤2P(7/5)^s con P=12(B+2)+⌊log₂ K⌋+17. Lean recibe la estimación de Evertse hasta tres términos para la constante K.

En ciclos, con Rhin y Evertse, mejora la [cota por orden](cadenas/ORDEN_EXACTO_CAMALEONAS.md). Para A≥2 fijo, los giros de orden ≥A necesitan al menos A ln n/ln(7/5)−O_A(ln ln n) diferencias. Con L=ln n/ln(log₂ 3) el coeficiente de L pasa de 2 a 2,737585… para todos los propios y de 3 a 4,106378… si se retira la media vuelta. El umbral no es explícito.

En un ciclo positivo entero que no pase por 1, la palabra de paridades de período mínimo debe tener [al menos 102 desacuerdos con cada rotación propia](ciclos/AJUSTE_CAMALEONAS.md). Si el período es par, [las dos mitades difieren en al menos 82 posiciones](ciclos/MEDIA_CAMALEONAS.md). Eso da 164 al comparar la vuelta con su rotación de medio período. El [giro de un tercio o dos tercios](ciclos/TERCIOS_CAMALEONAS.md) exige al menos 238 diferencias en la vuelta y, en tres filas de igual longitud, al menos 119 columnas con ambas paridades. Desde período 2^100, la cota general para cada giro es 134. Lean comprueba la deducción con las hipótesis externas declaradas en la nota. El argumento no excluye todos los ciclos ni alcanza por sí solo a las trayectorias que crecen sin repetirse.

La [distribución de los giros](ciclos/ORDEN_CAMALEONAS.md) limita a 17S² los desplazamientos propios con hasta S diferencias. Tras la [cota inicial de 82](ciclos/GIROS_CAMALEONAS.md), la [altura de la ventana](ciclos/PESO_CAMALEONAS.md) eleva la cota a 94 y el [peso final](ciclos/CIERRE_CAMALEONAS.md) a 100. La [duración de los tramos descendentes](ciclos/AJUSTE_CAMALEONAS.md) descarta las seis distancias que quedaban para 100. La prueba incluye todo orden de giro y usa las premisas de Bařina y Rhin.

La [cota de raíz](ciclos/RAIZ_CAMALEONAS.md) extiende el cálculo a cualquier presupuesto de diferencias. Si L=log n/log(log₂ 3)≥33554432, cada giro propio exige al menos L+√L/10 diferencias con Rhin. Sin exigir cierre, la misma nota limita la duración de una comparación mientras las dos fases sigan siendo distintas.

## El mismo valor en el corte

Si Collatz falla, una misma órbita que nunca llega a 1 se puede colocar después de prefijos controlados a escalas arbitrariamente grandes, en una sola de las tres filas. Los [perfiles](PERFILES_CAMALEONAS.md) precisan cómo elegir el corte entre el prefijo y la órbita. Lean prueba que Collatz equivale a que el mínimo del valor en ese corte tienda a infinito. El [filtro por mitades](FILTRO_CAMALEONAS.md) compara palabras de pesos distintos. Elimina una proporción que tiende a uno entre las palabras con perfil, pero conserva todos los posibles testigos de origen pequeño.

**Dos lecturas separadas.** Para comprobar el [enlace exacto entre mitades](EMPALME_CAMALEONAS.md) bastan las posiciones de los últimos E impares de la primera mitad, una vez comprobadas las hipótesis de tamaño y perfil. Con el valor del corte acotado y a gran escala, otras paridades iniciales determinan el origen. Entre ambos tramos queda un hueco de al menos ⌊k/2000⌋ entradas. Cada una de ellas ya está fijada por el origen.

## Qué aporta el orden de los impares

Numeramos los impares desde 1 en cada mitad, dejando los pares a cero. El 27 tiene 28 [diferencias de ordinal](RANGOS_CAMALEONAS.md) al comparar sus dos mitades de 35 entradas. Para los [tres niveles de peso](MITADES_CAMALEONAS.md), si las diferencias caben en un número fijo de intervalos que cubren hasta una décima parte de cada mitad, se demuestra la cota de Rozier con C=0 a partir de una escala dependiente de ese número. Esa prueba usa Evertse y Lean comprueba la reducción. Si hay [un intervalo de marcas iguales](MITADES_CAMALEONAS.md#un-tramo-común-desde-la-primera-escala) de al menos cuatro quintos de la mitad, Lean demuestra C=0 desde la primera escala sin insumo externo.

## Un criterio por el número de tramos

Sea m el mínimo de tramos de las primeras j entradas. **Collatz equivale a que cada origen positivo tenga algún j con 400m>161j+350.** Un cruce da llegada a 1 hasta j+80 o descenso estricto en j. Sigue abierto que todos crucen. La [cota individual y la de tamaño](TAMANO_CAMALEONAS.md) precisan la diferencia. En las primeras bajadas, el límite superior óptimo de m/j cuando j crece es (7−6 log₃2)/8, aproximadamente 40,1803 %.

**Una familia con diferencias dispersas.** Se pueden mezclar dos pares de bloques en cualquier orden. Los dos conservan la [fracción 4/11](FRACCIONES_CAMALEONAS.md). En su parte concatenada difiere exactamente la mitad de las marcas. Lean demuestra la cota de Rozier con C=0 en las tres filas desde k=1, incluso para las mezclas que exigen un número creciente de bloques. La misma técnica cubre el intercambio cada veinte posiciones.

## Qué se sabe del origen n positivo

- Una fase fija de −g se copia j pasos exactamente cuando 2^j divide a n+g. Por ejemplo, 63 imita a −1 seis pasos porque 63+1=64.
- Con [a lo sumo R tramos](PRECIO_DE_LAS_IMITACIONES.md), para R fijo y cada ε>0, se obtiene n≥c(R,ε)·2^((1−ε)j). La prueba escrita usa a Evertse. Lean comprueba el paso desde la estimación aritmética hasta la trayectoria. La constante no es explícita y depende de R.
- También se tratan [un número fijo de pares o de rachas y palabras periódicas](PARES_FIJOS.md). Para [un único par](abc/VERIFICACION_ABC.md) hay además una prueba formal completa de la cota exponencial. La [prueba de C>1,19105](UN_PAR_DE_ROZIER.md) descarta C=1 en la normalización exacta de LBH sin prefactor.

## Qué bastaría para Collatz

Si q es el número de entradas impares, la [hipótesis de Rozier](https://www.ipgp.fr/~rozier/pub/LBHv4.pdf) pide n≥2^((1−H(q/j))j)/j^C con H la entropía binaria. La reducción en Lean pasa de [cuatro proporciones](NIVELES_DE_ROZIER.md) a [tres](TRES_NIVELES.md). Basta esa desigualdad para orígenes coprimos con 3 y para (j,q) igual a cualquier múltiplo positivo de (654,412), (569,378) o (449,330), con un C común.

Las tres cotas siguen abiertas. En particular, en estas proporciones el número de pares crece linealmente con j. La primera proporción ya exige al menos 46k/21 tramos. La cota de tamaño para muchos tramos pierde información cuando ya se fija q. En la [reducción por diferencias](RestosMitades.lean) faltan los casos que escapan a los criterios de coincidencia, intervalos y fracciones. La [reducción por perfiles](EMPALME_CAMALEONAS.md) exige descartar un mismo valor en el corte para escalas arbitrariamente grandes.
