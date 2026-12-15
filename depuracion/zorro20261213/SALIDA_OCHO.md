# Ratón y Leonas · Ocho vecinos a la salida

15 de diciembre de 2026 · [La rama impar](RAMA_IMPAR.md) · [Prueba por fases](../raton20261212/PRUEBA_POR_FASES.md) · [Cortes anteriores](QUINCE_MENOS.md) · [Tablero](VARIACIONES.md)

**Cada una de las 6800 clases pendientes contiene infinitas progresiones con un visitante menor demostrado.** Para cada longitud s≥8 de la racha de impares que comienza en el corte 16, dos condiciones de salida funcionan en las 6800. Sus tiempos de encuentro crecen con s. El [teorema de existencia](SalidaProgresion.lean) vale en cualquier clase módulo 589824.

El ensayo con ocho visitantes cubre en densidad natural el 8,95838 % de los números de las clases pendientes. Combinado con F, C₁ y C₂ del corte 19, cubre el 27,91978 % de esa población. Siguen quedando casos en cada clase. La conclusión es un enlace con un menor. Para llevar la copa al 1 aún se necesita la reducción en los demás orígenes o una prueba de convergencia de los destinos.

## Dos condiciones que funcionan en todas las clases

Usar T en positivos, con T(x)=x/2 en el par y T(x)=(3x+1)/2 en el impar. Los relojes empiezan en cero y siguen después del 1. Sea n≥5. Poner X=T¹⁶(n)+1 y escribir X=2ˢq con q impar. Para s≥8 poner d=s−8. Basta que

    3ᵈq ≡ 2079341 o 2091215   (mod 2²¹).

Hay un m positivo menor que n y j=0 o 16 tales que

    T^(16+s+21)(n) = T^(j+d+21)(m).

**Construcción del menor.** Sea z=X/256. Las congruencias implican z≥2. Si alguna de las primeras 16 entradas fue par, usar m=z−1 y j=0. Con al menos un par se tiene 2¹⁶X≤3¹⁵(n+2). Se demuestra por inducción en la longitud usando 2(Tx+1)≤3(x+1) y la igualdad 2(Tx+1)=x+2 en el par. Para n≥5, 3¹⁵(n+2)<2²⁴(n+1), de donde m<n.

Si las 16 fueron impares, n+1=2¹⁶b y X=3¹⁶b. Entonces 256 divide a b. Usar m=(n+1)/256−1 y j=16. Es positivo, menor y llega tras sus 16 entradas impares a z−1. [SalidaOcho.lean](SalidaOcho.lean) cubre los dos casos y el borde n=5.

**La reunión.** En ambos casos Tʲ(m)+1=2ᵈq. Tras s pasos más desde el centro y d desde el visitante, los dos sitios son 3⁸(u+1)−1 y u, con u=3ᵈq−1 par. A los 21 pasos siguientes coinciden. Para los dos residuos u₀ basta verificar en el representante la igualdad de los valores y una diferencia de ocho en los pesos. La elevación a u=u₀+2²¹t conserva la igualdad. [SalidaFamilias.lean](SalidaFamilias.lean) prueba `dosRestos`, `ganaOcho`, la reunión general y la equivalencia con resolver lo que queda fuera de `Gana` en las clases de Ratón.

**Realización en cada clase.** Si n=r+589824a entonces X=T¹⁶(r)+1+3ᵖa, con p=2 más el peso de las 16 entradas desde r. Para cada s=8+d y cada resto permitido, se fija un único a módulo 2^(s+21), pues ambos coeficientes 3ᵖ y 3ᵈ son impares. Cada condición da una progresión infinita de paso 589824·2^(s+21). [SalidaProgresion.lean](SalidaProgresion.lean) construye soluciones por encima de cualquier umbral sin suponer que un recorrido finito las agote. Entre las salidas de longitud s fija las dos condiciones ocupan 2 de 2²⁰ posiciones, es decir 1/524288.

**Ejemplo.** En la clase 32767 módulo 589824, n=184344054235135 tiene s=8. Su visitante m=157662373198444 alcanza en 21 pasos el mismo sitio 13317783558362 que n en 45. El ejemplo usa la primera condición. El [control del cruce](verificar_balance_salida.py) distingue la contribución de esta regla de los cortes anteriores.

## Cómo se eligieron los vecinos

Para 1≤k≤8 se impone s≥k y se busca un menor que llegue a X/2ᵏ−1. Al fijar la clase r de Ratón, esta condición elige una sola subclase módulo 589824·2ᵏ. En ella el destino es afín con pendiente 3ᵖ. Se prueban el término constante y la pendiente del menor por [inversas](RAMA_IMPAR.md#qué-obliga-una-sola-familia-afín). Cada éxito se conserva al restringirse a una racha mayor, manteniendo k. El índice k permite elegir un vecino más distante que el de C₂.

Para usar un vecino válido hay que comprobar la reunión. Poner W=3ˢq. Al primer par el centro vale W−1 y el visitante después de s−k pasos adicionales está en W/3ᵏ−1. Para u=W/3ᵏ−1 exigimos

    T²¹(u)=T²¹(3ᵏ(u+1)−1),
    peso₂₁(u)=k+peso₂₁(3ᵏ(u+1)−1).

Se prueba la condición en u mod 2²¹. La segunda igualdad controla el coeficiente al levantar. Se incluyen reuniones anteriores que ya persisten. Es una prueba suficiente. Si falla, los dos caminos aún podrían juntarse más tarde o a relojes distintos.

| k | padres con visitante para k | con alguno hasta k | primer plazo de reunión afín | salidas que se reúnen para k | nuevas si se admiten todos hasta k |
|---:|---:|---:|---:|---:|---:|
| 1 | 1915 | 1915 | 2 | 587087 | 587087 |
| 2 | 4005 | 4005 | 8 | 125598 | 0 |
| 3 | 5010 | 5015 | 8 | 66839 | 2756 |
| 4 | 6094 | 6094 | 14 | 8080 | 0 |
| 5 | 6610 | 6610 | 14 | 4216 | 126 |
| 6 | 6728 | 6728 | 18 | 352 | 0 |
| 7 | 6790 | 6790 | 18 | 177 | 1 |
| 8 | 6800 | 6800 | 21 | 2 | 0 |

Las dos primeras columnas de cifras cuentan padres, las dos últimas cuentan salidas entre 2²⁰ valores impares de W módulo 2²¹. Un mismo W determina los ocho u por inversión de 3ᵏ. Los plazos y el octavo nivel se eligieron tras explorar los resultados. Son mínimos en la búsqueda indicada. Para diez clases sólo se encontró visitante de nivel ocho entre los ocho ensayados, cinco con resto binario 32767 y cinco con 49151. Cinco clases admiten el segundo nivel y carecen del tercero.

**Por qué se repiten las reuniones.** Para w≡3 mod 4 los sitios w−1 y 3w−1 se reúnen en dos pasos y sus pesos difieren en uno. Es `gemelos` en Lean. Si W≡1 mod 4 ya funciona k=1. Si W≡3 mod 4, cada k par y su anterior se reúnen entre sí a dos pasos. Por eso un k par no aporta salidas nuevas cuando están todos los anteriores. Puede ser indispensable si el anterior carece de visitante menor. Para comprobar la simetría, el código de éxitos de 3W se obtiene del de W≡3 mod 4 desplazándolo una posición y agregando el primer éxito. En las ocho posiciones se descarta el bit saliente.

## Qué gana la copa

Se da a cada uno de los 6800 restos su densidad natural relativa, 1/6800. La longitud s exacta tiene peso 2^(−s−1) desde s=0. Condicionado a s, W mod 2²¹ es uniforme entre impares. Esto se deduce de la congruencia para el mismo parámetro a de arriba. La cola s≥8 pesa 1/256. Su distribución de W es la misma, y ya se pueden usar los ocho niveles. Así se suma la cola entera sin truncarla.

Para cada padre se conserva un código de ocho bits P con un bit por visitante disponible. Para cada salida se conserva un código E según las reuniones. Si el primer nivel en ambos es k, se requiere s≥k y la contribución es 2^(−k) para esa pareja. Si no coinciden, la contribución es cero. No se multiplican probabilidades marginales de los visitantes. Para s≥8 hay 1486265934 parejas con éxito entre 7130316800. Usar sólo el primer visitante disponible daría 1465225121.

El [balance](evidencia_balance_salida.txt) usa como denominador común 6800·2²⁸=1825361100800. A cada h se vuelve a aplicar la búsqueda binaria F y C₁ o C₂ de [Quince menos](QUINCE_MENOS.md), sin los tres padres ya retirados. Los primeros tres cortes recuperan sus datos y el de 19 amplía el control.

| h | aciertos binarios previos | masa común en el denominador | unión dentro de los 6800 | cubierto entre todos los positivos |
|---:|---:|---:|---:|---:|
| 16 | 0/1360 | 0 | 8,95838 % | 98,95039 % |
| 17 | 228/2720 | 0 | 17,34074 % | 99,04703 % |
| 18 | 856/5440 | 0 | 24,69368 % | 99,13180 % |
| 19 | 2446/10880 | 64256737280 | 27,91978 % | 99,16900 % |

En h=18 todos los éxitos binarios tienen s=0. En h=19 son 1851 con s=0 y 595 con s=1. En estos últimos sólo k=1 es posible y el origen ya fija W módulo 4. Al descontar el solape, la salida añade 99266105651 unidades. La unión en las clases pendientes es 509636809011/1825361100800. Al incorporar la cobertura previa de Ratón y las quince clases retiradas da 157013950107955/158329674399744 entre todos los positivos. Se cuenta la existencia certificada de un enlace a un menor para n≥2. El 1 es la base.

## Evidencia y límites

La regla general, los dos residuos de k=8, la existencia sin techo y el paso al mapa clásico se verificaron en Lean 4.32.2. Los axiomas impresos están contenidos en propext, Classical.choice y Quot.sound. La tabla, la exhaustividad de los recuentos con estas reglas y las densidades tienen justificación escrita y doble cálculo entero. La cobertura contada puede ser inferior al conjunto definido por `Gana`, que permite otros visitantes.

El [control](control_salida_ocho.py) guarda los [testigos por padre](vecinos_20261215.jsonl) en orden k=1…8. Cada entrada da origen, reloj y pendiente o un valor nulo. El [histograma de salidas](cruces_salida_20261215.json) incluye la huella SHA-256 de un byte por W en orden creciente. El [segundo recorrido](verificar_salida_ocho.py) reconstruye las clases desde sus cifras y calcula directamente los 1048576 códigos. [Balance](balance_salida_ocho.py) y [contraste](verificar_balance_salida.py) cruzan las dos reglas con métodos inversos y directos. Los [votos por padre](clases_vecinos_20261215.jsonl) y [cuatro conteos](balance_salida_20261215.jsonl) se guardan en SQLite.

Tras [preparar las dependencias](RAMA_IMPAR.md#reproducción), seguir en la misma carpeta con Python 3 y NumPy para el segundo recorrido.

```bash
for i in SalidaOcho SalidaFamilias SalidaProgresion
do
    lean -o "$LEAN_PATH/$i.olean" "$i.lean"
done
python3 -B control_salida_ocho.py --salida "$LEAN_PATH"
python3 -B balance_salida_ocho.py --directorio "$LEAN_PATH"
python3 -B verificar_salida_ocho.py --directorio "$LEAN_PATH" --pendientes "$LEAN_PATH/pendientes.txt" --base ../../afirmaciones.db
python3 -B verificar_balance_salida.py --directorio "$LEAN_PATH" --base ../../afirmaciones.db
```
