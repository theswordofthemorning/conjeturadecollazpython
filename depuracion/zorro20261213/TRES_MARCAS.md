# Tritonas y Vicuñas · Tres marcas y treinta intercambios

14 de diciembre de 2026 · [Recorrido](RECORRIDO.md) · [Las dos primeras marcas](RUPTURA.md) · [Orden de inducción](ORDEN.md)

**La primera salida que pierde las dos marcas ocurre a los doce pasos.** Con una tercera marca quedan cubiertas las salidas de las 30 clases de primer intercambio hasta ese plazo. En esas clases se puede cambiar el orden de inducción según la marca. Los pesos enteros mínimos que dan la menor densidad de preguntas pendientes son **13, 21 y 43**. Esta optimalidad se refiere a tres pesos constantes con el orden H₄ y las reglas de esta ficha.

| Filas usadas | Pesos en orden M, N, O | Densidad de preguntas en S |
|---|---|---:|
| 6, 7, 11 originales | 1, 1, sin O | 492130711/544195584 |
| Esas tres y la nueva de 12 | 1, 1, 1 | 11798396693/13060694016 |
| Las mismas cuatro | 19, 31, 42 | 3932791493/4353564672 |
| Las 30 hasta 12 | 1, 1, 1 | 491078994941/595077871104 |
| Las 30 hasta 12 | 13, 21, 43 | 106072784359937/128536820158464 |

La última fracción es aproximadamente 82,5233 %. Mide la parte de S que esta reducción pide demostrar. Se dejan todas las preguntas fuera de las filas elegidas. No se estima la frecuencia de contraejemplos.

## Mapa y primera pérdida

T divide por dos al par y lleva al impar a (3x+1)/2 sobre los positivos, incluso tras 1. P(x) significa que las órbitas de x y 3x+2 se encuentran a relojes posiblemente distintos. Basta P sobre S, los x≡8 módulo 12, por [Orden](ORDEN.md). Para clasificar los intercambios se usa un solo reloj, con pesos iniciales 0 y 1 por el factor tres. Cada peso suma las entradas impares anteriores. Se corta en la primera fusión con pesos iguales o en la primera reaparición positiva de la forma (y,3y+2) o (3y+2,y), con una unidad más de peso en el sitio 3y+2. Sólo el último caso es intercambio.

Para z positivo sean k=v₃(z+1) y U=2ᵏ(z+1)/3ᵏ. La marca M exige U≡1 módulo 3. N y O exigen k≥2 y respectivamente U≡56 o U≡20 módulo 81. Son disjuntas. Si y+1=2ˢq con q impar, el primer argumento par tras los pasos impares comunes es v=3ˢq−1. El valor de U se conserva y P(y) equivale a P(v).

| Plazo L | 1 a 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Salida M | 0 | 1 | 1 | 1 | 3 | 4 | 6 | 12 |
| Salida N | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| Salida O | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |

[El control finito](control_marcas.py) recorre los restos módulo 2ᴸ múltiplos de cuatro. En cada plazo las paridades, los pesos y las igualdades con pendientes correspondientes son invariantes por levantamiento. Al restringir a S, una salida y de peso p varía en saltos de 3^(p+1). Esto fija k y al menos una cifra de U en todas las filas, al menos cuatro en las dos que pierden M. Así el [conteo](evidencia_marcas.txt) prueba la primera fecha. El [núcleo de Lean](Treinta.lean) verifica por separado la validez de las treinta filas dadas y la cobertura de sus salidas por las tres marcas.

La nueva fila tiene

    x=740+4096t,    (T¹²(x),T¹²(3x+2))=(3y+2,y),    y=44+243t.

En S se tiene 3∣t. Como y+1=9(5+27t), la salida cumple O. Para t=0 se obtiene 44, para t=3 se parte de 13028 con marca M y se llega por 773 al par 1160 con marca O. Ninguno de estos dos pares es 2 módulo cuatro.

**Inversa exacta.** Un v positivo par es salida normalizada de esta fila en S si y sólo si cumple O. En efecto, si v+1=3ᵏb, con b impar y 3∤b, se necesita 2^(k−2)b=5+27t y 3∣t. La congruencia U≡20 módulo 81 permite dividir por cuatro y 5 es el menor representante positivo. Quedan determinados t y s=k−2. La otra dirección se obtiene normalizando y. [TresMarcas.pasos y ejemplo](TresMarcas.lean) formalizan el intercambio y la pérdida de ambas marcas en 44. La inversa es escrita.

## La reducción ponderada

Con j=max(k−4,0), sea H₄(x)+1=(x+1)(2/3)ʲ. Para un par x de marca a, medir cₐ(H₄(x)+1) con cₐ positivo. Aplicar esta selección a los x de S.

1. Fuera de las filas pedir siempre P(x).
2. Dentro de una fila con salida y, pedir P(x) sólo cuando x tiene marca, el par normalizado v no es 2 módulo cuatro y el rango de v es al menos el de x.

[TresMarcas.general](TresMarcas.lean) demuestra la equivalencia con Collatz para pesos naturales y cualquier relación de filas que transporte P a una entrada admitida. [TresMarcas.Treinta.reduccion](Treinta.lean) la aplica a las treinta con los pesos indicados. La misma inducción vale con tres pesos reales positivos porque bajo cada cota de rango hay sólo finitos pares de una marca y un argumento.

La prueba formal evita calcular valoraciones. Una entrada z es positiva, tiene 3∣z+1 y es par o satisface 81∣z+1. Al avanzar por pasos impares comunes hasta el par x se conserva la marca. Si x≡2 módulo cuatro la fusión es directa. En una fila se puede adelantar y a otra entrada admitida w. Si su rango cᵦ(w+1) es menor que cₐ(z+1) se aplica inducción fuerte. Cuando ninguna w sirve y falla la fusión, z atestigua que la pregunta está seleccionada. Terminada la inducción para las entradas admitidas, las demás preguntas dentro de las filas se transportan a una de ellas sin exigir descenso.

Para ver la coincidencia con la regla de H₄, el menor z admitido que llega al par marcado x por pasos impares comunes es H₄(x). Cada paso hacia atrás sustituye un tres por un dos y exige conservar al menos cuatro factores de tres si se llega a un impar. En las salidas de estas filas kᵧ=v₃(y+1) vale uno o dos. El primer w admitido avanzando desde y se obtiene tras r=min(s,4−kᵧ) pasos, exactamente H₄(v). Los pasos positivos aumentan el argumento. Las marcas no cambian en estos recortes.

## Cálculo de la densidad

Se usa densidad natural relativa dentro de S. En una fila x=R+2ᴸt, y=Y+bt de marca de salida j, poner m=4−kᵧ y D=max(0,k−4)+min(s,m). Para marca de entrada i la razón entre rangos de salida y entrada es

    (cⱼ/cᵢ)(3/2)^D (y+1)/(x+1),
    (y+1)/(x+1) = [b+E/(x+1)]/2ᴸ,    E=(Y+1)2ᴸ−b(R+1)>0.

Sea h el mayor entero tal que (cⱼ/cᵢ)(3/2)^h b<2ᴸ. Con D>h siempre falla el descenso. Para D≤h sólo puede fallar en un conjunto finito, pues basta tener

    x+1 > E / [2ᴸ(cᵢ/cⱼ)(2/3)^h−b].

Los [controles físicos](control_treinta.py) excluyen excepciones para los pesos 13,21,43. Con otros pesos la densidad ignora los casos finitos y la selección de Lean siempre compara los rangos efectivos.

En cada fila la masa en S es 2^(2−L). Por coprimalidad, k≥d tiene probabilidad 3^(1−d) para d≥1 y s≥e tiene probabilidad 2^(−e) para e≥0, independientemente. Dado k, las 54 unidades U módulo 81 son equiprobables. Dado s, cada una de las dos unidades de q módulo cuatro tiene masa 1/2. Las colas de ambas valoraciones tienen densidad tendiente a cero.

Para h≥m, el fallo D>h implica k≥5. Su masa dentro de la fila, antes de exigir marca o descartar fusión, es

    F(m,h) = ∑_{r=0}^m 3^(r−h−4) / 2^(r+[r<m]).

En efecto, para r=min(s,m) se requiere k≥h+5−r. Para cada entrada i multiplicar la contribución de la fila por nᵢ/108, con (n_M,n_N,n_O)=(27,1,1). El factor 108 incluye la mitad que no se fusiona por la regla del par. Si h<m usar F(m,m) da una cota inferior válida, restringiendo el conteo a D>m. Esta precaución permite comparar también pesos extremos.

### Coste de admitir O en las cuatro filas

Se conservan las tres filas originales de [Ruptura](RUPTURA.md) y se añade la de 740. Con pesos iguales los h respectivos son 4,3,5,6. La nueva fila tiene masa 1/1024 y el fallo pesa 7/118098 dentro de ella. Las contribuciones de fallo por marca de salida, ya multiplicadas por la masa de las filas y antes de filtrar por la entrada y la fusión, son

    A=97/839808,    B=7/20155392,    C=7/120932352.

Admitir O en las tres filas antiguas añade (A+B)/108=2335/2176782336 de S. El ahorro en la nueva fila es 1/1024−29C/108=12754381/13060694016. Al ponderar con 19,31,42 se ahorra además 11107/6530347008 de S. [El control](evidencia_marcas.txt) incluye 18000 comparaciones físicas en los bordes de entrada y salida.

| Fila | h para entrada M | h para N | h para O |
|---|---:|---:|---:|
| 6 | 4 | 6 | 6 |
| 7 | 3 | 5 | 5 |
| 11 | 4 | 5 | 6 |
| 12 | 5 | 6 | 6 |

**Óptimo de las cuatro.** Llamemos d al incremento de h al pasar de la marca posterior a la anterior en cada par ordenado MN, MO, NO, y e al incremento en sentido contrario respecto de pesos iguales. Las dos filas que salen a M tienen el mismo factor (3/2)^h b/2ᴸ con pesos iguales. Los factores por marca son 729/1024, 59049/65536 y 177147/262144. El producto de dos distintos por (3/2)² supera uno. Multiplicando las dos desigualdades estrictas resulta d+e≤1.

Antes de dividir por 108, cada par tiene costes básicos (X,Y) iguales a (A,27B), (A,27C) y (B,C), respectivamente. Para d≤0 el primer coste es al menos X. Para d≥4 el segundo es al menos 27Y. Para d=1,2,3 la suma es al menos X·3^(−d)+Y·3^(d−1), usando F(m,h+1)=F(m,h)/3. Los umbrales utilizados para estas cotas siguen siendo ≥m. Los mínimos únicos se dan en d=2,2,1 y e=1−d. Se alcanzan simultáneamente con los pesos de la tabla. [TresMarcas.minima](TresMarcas.lean) certifica que 19,31,42 son los menores enteros componente a componente en los tres intervalos abiertos resultantes. También 50,81,110 alcanza la misma densidad.

### Óptimo de las treinta

La masa cubierta por las filas disjuntas es 179/1024. En la parte variable de la suma se agrupan de nuevo las contribuciones por pares de marcas. Para cada par ij de la lista MN, MO, NO se estudia t=cⱼ/cᵢ. En t≤1 basta la contribución de j hacia i en 1 como cota inferior y en t≥6 la de i hacia j en 6. Entre 1 y 6 se corta en cada posible cambio de max(m,h). Para una fila que sale a i son los puntos b(3/2)^d/2ᴸ con d≥m+1. Para una que sale a j son sus recíprocos. Se para al superar 6 en la expresión sin invertir. La función es constante entre cortes. En un corte, la igualdad de pendientes impide el descenso, por lo que se comprueba también ese punto.

[El cálculo racional](evidencia_treinta.txt) examina 31, 32 y 9 intervalos respectivamente. El mejor intervalo de MO exige c_O/c_M>1594323/524288. El producto de los extremos superiores de los mejores de MN y NO es menor. Por tanto hay que abandonar al menos uno de los tres mínimos por separado. El incremento menor corresponde al segundo intervalo de NO por orden de coste. Se obtiene simultáneamente la cota inferior con

    6561/4096 < c_N/c_M < 32768/19683,
    1594323/524288 < c_O/c_M < 65536/19683,
    531441/262144 < c_O/c_N < 131072/59049.

En estos intervalos todos los h son ≥m y las cotas de densidad son exactas. Los extremos no mejoran el resultado. [TresMarcas.Treinta.minima](Treinta.lean) verifica que 13,21,43 cumplen las desigualdades y que todo triple natural en esta región es al menos tan grande en cada coordenada.

## Evidencia y límite

Desde esta carpeta, con las [dependencias de QuinceMenos](QUINCE_MENOS.md#reproducción) compiladas en el mismo `LEAN_PATH`,

```bash
set -eo pipefail
for m in Intercambios Orden Ruptura TresMarcas Treinta
do
    lean -R .. -o "$LEAN_PATH/$m.olean" "$m.lean"
done
python3 -B control_marcas.py --valoracion 13 | diff -u evidencia_marcas.txt -
python3 -B control_treinta.py --hasta 12 | diff -u evidencia_treinta.txt -
```

Lean 4.32.2 comprueba los intercambios usados, las reducciones y los mínimos enteros dentro de las regiones dadas. Las consultas `#print axioms` usan a lo sumo propext, Classical.choice y Quot.sound. La exhaustividad a doce pasos, las densidades y la identificación de las regiones óptimas proceden del argumento escrito y los cálculos exactos. A los catorce pasos aparece una [salida fuera de S](FUERA_MARCAS.md) que exige otro tratamiento. Sigue abierto demostrar P para todas las preguntas seleccionadas.
