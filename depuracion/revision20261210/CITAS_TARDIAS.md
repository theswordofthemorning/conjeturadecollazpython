# Vicuñas. El cuarto puede ser el único que llegue y adelantarse al descenso por un tiempo arbitrario

En la rampa de **longitud fija t=12** con una sola división antes de la siguiente subida, hay en cada sector familias donde la primera visita del cuarto ocurre arbitrariamente tarde y todavía se adelanta al descenso por un número arbitrariamente grande de pasos. Ninguno de los tres vecinos más próximos visita el tramo anterior al descenso. Estas tres afirmaciones valen juntas en un conjunto de densidad positiva para cada repetición del bloque que se describe a continuación. Se conservan los supervivientes del inventario a 32 pasos y de la criba sincronizada a 20.

Usamos el atajo positivo y el reloj del candidato para fechar la visita. D es el primer paso con valor estrictamente inferior a m. Una clase de paridades da una cita equilibrada si candidato y visitante coinciden en valor y número acumulado de impares al mismo paso. El paso a visitantes de cualquier reloj se justifica al final.

| Sector | Repeticiones | Primer paso de cita J | Impares q en la cita | Primer descenso en densidad |
|---|---:|---:|---:|---:|
| 3 (+) | k≥9 | 26+33k | 15+21k | D=⌊q log₂3⌋+1 |
| 7 (−) | k≥9 | 30+3k | 18+2k | D=⌊q log₂3⌋+1 |

Así D−J crece como (21 log₂3−33)k o (2 log₂3−3)k, con error acotado. Ambos coeficientes son positivos, pues 3²¹>2³³ y 3²>2³. La fecha J es la primera visita **del cuarto**. El inventario de referencia tiene plazos fijos para otros alumnos.

## El tramo que se puede repetir

Sean x la posición del cuarto, y la del candidato y z la posición común de los tres primeros. En el sector 3 se parte de m≡110591 módulo 2¹⁸ y se observan los sitios en e=18. En el sector 7 se parte de m≡487423 módulo 2¹⁹ y e=19. La iteración del representante deja los siguientes datos. Las relaciones se mantienen en todos los traslados, pues sumar 2ᵉ al candidato añade 3ˢ al sitio de peso s.

| Sector | (x, y, z) en el representante | Pesos en el mismo orden | Relaciones en la clase |
|---|---|---|---|
| 3 | (224198, 672605, 2017817) | (12, 13, 14) | y=3x+11, z=3y+2 |
| 7 | (1482218, 13340000, 4446667) | (13, 15, 14) | y=9x+38, y=3z−1 |

Para programar un bloque de L pasos basta indicar el resto de y módulo 2ᴸ. En el sector 3 escogemos y≡−91 y en el sector 7 escogemos y≡−7. Las relaciones de la tabla fijan los restos de (x,y,z) como (−34,−91,−271) y (−5,−7,−2). Son representantes **de paridad**. Los enteros del candidato y sus vecinos siguen siendo positivos. Cualquier entero del mismo resto tiene durante L pasos las mismas paridades que el representante con signo, por la fórmula afín.

En el primer sector −34 y −91 regresan a sí mismos en once pasos, con siete impares. Tomamos L=33k. Los dos pesos aumentan en 21k. Desde −271 se llega a −5 con 18 impares en los primeros 33 pasos, y las siguientes repeticiones de 33 aportan 22 cada una. La ventaja del trío sobre el candidato al acabar las repeticiones es k−3. En el segundo sector −5 y −7 regresan en tres pasos, con dos impares. Tomamos L=3k. Desde −2 se pasa a −1 y todas las salidas siguientes son impares. La ventaja del trío pasa a k−2. En los dos sectores los pesos del cuarto y del candidato mantienen su diferencia al terminar cada repetición. Sus referencias también regresan a las mismas posiciones. Se conservan por ello exactamente las relaciones y=3x+11 o y=9x+38.

## La primera cita y el descenso

Después de los bloques se prescribe una palabra más. En el sector 3 el candidato hace 00100100 y el cuarto 11000001, con 0 par y 1 impar. En el sector 7 las palabras son 10000100100 y 11100010001. Son compatibles con las relaciones anteriores. Basta comprobar los restos de ambas entradas en una realización del cierre en cada sector. El resto de y determina el de x ya que el coeficiente de x es impar. En el primer caso, los numeradores finales sobre 2⁸ son 9y+44 y 27x+143, que coinciden. En el segundo, sobre 2¹¹ son 27y+361 y 243x+1387, también iguales. En ambos casos el paso final del candidato es par y el del cuarto impar. Así antes de ese paso sus contadores diferían y la persistencia excluye una cita equilibrada anterior.

Para k=9, las comparaciones enteras 3ˢ≥2ⁱ en **todos** los prefijos i del candidato hasta J se comprueban con las palabras de las tablas. Al repetir otro bloque, dentro del nuevo bloque y del cierre las pendientes se multiplican por 3²¹/2³³ o 9/8, ambas mayores que uno, respecto al bloque precedente o al cierre anterior. Por inducción, el candidato permanece a su altura inicial o por encima hasta J incluido. Durante el cierre el candidato sólo añade dos o tres impares, menos que la ventaja del trío. En particular éste sigue por delante al reunirse el cuarto y el candidato. Ninguno de los tres primeros pudo haberse reunido equilibradamente antes, pues seguiría reunido.

Se añaden ahora divisiones pares del candidato hasta D. Su peso ya no crece y el del trío no disminuye. Se mantiene la separación de los tres. Cada prefijo hasta D−1 conserva pendiente ≥1 y en D es <1. La comparación de signo en D se estabiliza para m grande porque su término independiente es constante en la clase. Las palabras determinan una clase módulo 2ᴰ, de densidad relativa 2^(15−D) dentro del sector inicial. Para cada k fijo, las visitas desequilibradas de los cuatro vecinos a cualquiera de los sitios anteriores a D tienen densidad cero en esa progresión, incluso si su propio reloj carece de tope. Se aplica el [lema de visitas tardías](../revision20261209/RADIO_ANTES_DEL_DESCENSO.md#por-qué-basta-comparar-al-mismo-paso) antes de hacer crecer k.

Los primeros 32 bits de m son 912371711 y 3227480063 respectivamente para todo k≥9. El árbol inverso de peso fijo a 20 no tiene menor en ningún caso. Desde el paso 7 del candidato los sitios módulo 3⁷ ya son independientes del resto ternario inicial. El cotejo con un representante de resto cero pasa los filtros de siete impares hasta 32 en ambas extensiones. Los primeros seis pasos y la criba directa conservan los mismos 10 484 restos módulo 3⁹ que el [cómputo previo de la misma rampa](REVISION_DE_RUTAS.md). Los bordes y el censo de los triángulos son los del [inventario a 32](../revision20261209/INVENTARIO_POR_CANDIDATO.md). Por el teorema chino, la proporción que realiza esta construcción **y** supera ambos inventarios es, dentro de cada sector, al menos (10484/19683)·2^(15−D).

Con k=100, las citas ocurren en los pasos 3326 y 330, con descensos en 3353 y 346. La repetición aporta una familia para **cada** k≥9.

## Repeticiones en la rampa del manuscrito, t=512

Los [dos certificados exclusivos](VISITA_CONSTRUIDA.md#dos-sectores-donde-llega-sólo-el-cuarto-a-t512) permiten aplazar también sus citas. Se interrumpe cada palabra tres pasos antes de su cierre, en e=1285 o 1261. Allí y=x+1 con peso común y el trío lleva 59 o 66 impares de ventaja. En el primer sector se imponen los bits de x=−160, y=−159 durante 459 pasos. En el segundo, los de x=−150, y=−149 durante 555. Para determinar el modelo del trío se traslada el representante al valor formal de y por la relación z′=z+3^(w−q)(y′−y), usando los pesos w y q del trío y del candidato en e.

| Sector | Modelo inicial del trío | (x, y, z) al acabar el tramo | Ventaja del trío sobre el candidato |
|---|---:|---|---:|
| 3 | −2249619540105951894465928286513 | (−7, −5, −1) | −17 |
| 7 | −4608953417139030720744158324581525 | (−7, −10, −1) | −21 |

Se repite k veces un bloque de tres pasos. El cuarto y el candidato añaden dos impares por bloque y el trío añade tres. Se cierra con las palabras del candidato 111000001 y 010001, que añaden cuatro y dos impares. Las correspondientes del cuarto son 100100100 y 100100. La cita vuelve a ocurrir en el último paso, con paridades distintas en la entrada. En las repeticiones y al comenzar el cierre se recupera la misma relación afín entre cuarto y candidato porque sus referencias regresan y sus pesos crecen por igual. El cotejo en k=24 comprueba las pendientes de todos los prefijos y la compatibilidad del cierre. Para los siguientes k cada bloque adicional multiplica la pendiente por 9/8 y añade uno a la ventaja del trío.

Para cada k≥24, en el sector 3 se obtiene J=1753+3k y q=1135+2k. En el sector 7 se obtiene J=1822+3k y q=1182+2k. Tras la cita se añaden divisiones pares como en la rampa 12. Rige de nuevo D=⌊q log₂3⌋+1 en densidad y el adelanto también crece sin cota. En cada sector se obtiene al menos la fracción 2^(515−D), incluso condicionando a los supervivientes del inventario, dado que sus primeros 32 pasos están dentro de la rampa. [Verificador de las dos longitudes](repetir_cita.py). Para longitudes variables, la [construcción general](VISITA_CONSTRUIDA.md) fuerza la visita del cuarto. La [exclusión del trío](EXCLUSION_DEL_TRIO.md) extiende la exclusividad a cada longitud suficientemente grande y permite prescribir todas las fechas desde 13t.

[Lean 4.32.2](VicunasCitasTardias.lean) verifica la composición y repetición de los bloques con signo, sus pesos y retornos exactos y las dos identidades del cierre. Los dos cálculos de ciclos y el de los modelos en t=512 no requieren axiomas. Los otros tres lemas usan subconjuntos de `propext, Quot.sound`. La programación de congruencias, las comparaciones hasta el descenso y el paso a densidad tienen prueba escrita. [Cotejos y axiomas](evidencia_citas_tardias.txt).
