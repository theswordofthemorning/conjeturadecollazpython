# Tritonas y Vicuñas · Una segunda marca cambia el valor de una cifra

[Orden de inducción](ORDEN.md) · [Primera selección](PRECISION.md) · [Lean](Ruptura.lean) · [Control](control_ruptura.py) · [Resultados](evidencia_ruptura.txt) · [SQLite](VARIACIONES.md)

**El primer intercambio que pierde la marca anterior tarda 11 pasos.** El sitio 1052 conduce al 188. La segunda marca permite incluir esta fila en la inducción. Aparece un efecto medible al mover las dos precisiones. El beneficio de abrir una cifra binaria ya depende del número de cifras ternarias leídas.

## El primer cambio

Usamos el atajo T sobre enteros positivos, sin detenernos en 1. P(x) significa que x y 3x+2 se encuentran, con relojes independientes. Para detectar intercambios adelantamos ambos sitios el mismo número de pasos. Trabajamos sobre S, los x≡8 mod 12. Las densidades naturales se dan respecto del conjunto indicado.

Con x+1=3ᵏa y 3∤a, sea U(x)=2ᵏa. La primera marca M exige U≡1 mod 3. Para la tercera fila de la tabla de abajo,

    x = 1052 + 2048t,   t≥0,   3∣t en S,
    (T¹¹(x),T¹¹(3x+2)) = (3y+2,y),   y = 125 + 243t.
    y+1 = 9(14+27t),   U(y) ≡ 56 mod 81.

Si y+1=2ˢq con q impar, los s pasos impares sucesivos llevan a v=3ˢq−1. Cada paso sustituye un factor dos por un tres, conserva U y mantiene la forma de la pareja. Así P(x)⇔P(y)⇔P(v). En 1052 se tiene k=4, U≡46 mod 81. Sale y=125, v=188 con k′=3 y U≡56 mod 81. Este v tampoco se fusiona por la regla v≡2 mod 4.

El [barrido](evidencia_ruptura.txt) corta en la primera fusión equilibrada o reaparición de la pareja afín con pendientes correspondientes, en cualquier orden. Cuenta con pesos iniciales 0 y 1 por el factor tres de 3x+2. Para L de 1 a 5 no encuentra intercambio. Para L de 6 a 11 encuentra 1, 1, 1, 3, 4 y 7 clases respectivamente. Sólo la indicada pierde M **en la salida**. Se enumeran los restos binarios múltiplos de cuatro. Los sitios a tiempo L se levantan por sus pendientes y al restringir a S el salto de y es 3^(p+1), con p el peso del sitio menor. Se comprueba en cada clase que v₃(y+1)<p+1, de modo que la unidad módulo tres vale en toda la clase. La minimalidad de 11 procede de este conteo finito.

## La inversa identifica exactamente la marca

La segunda marca N exige k≥2 y U≡56 mod 81. Es disjunta de M. **Un v positivo par es salida normalizada de la fila 11 si y sólo si cumple N.** En efecto, escribiendo v+1=3ᵏb, el número b es impar y 3∤b. La condición equivale a

    2^(k−2)b = 14 + 27t,    t≥0,    3∣t.

Basta dividir por cuatro módulo 81 y observar que 14 es el menor representante positivo. Esto determina t y s=k−2. La recíproca sigue de y+1. En pasos impares hacia delante N se conserva. Al retroceder hasta conservar cuatro factores de tres tampoco se pierde. La desigualdad k≥2 importa en la inversa.

## Una inducción para las tres filas

Se conserva H₄(x)+1=(x+1)(2/3)^j con j=max(k−4,0). El indicador F es H₄(v)<H₄(x). El indicador C corresponde a fusión en dos pasos adicionales desde v, cuando v≡2 mod 4. En los tableros de plazo h también se pide L+s+2≤h para C.

| L | x | y | r | F | Peso de la fila en S | Fracción sin F dentro de la fila |
|---:|---|---|---|---|---:|---:|
| 6 | 56+64t | 8+9t | min(s,2) | j+r≤4 | 1/16 | 7/13122 |
| 7 | 108+128t | 23+27t | min(s,3) | j+r≤3 | 1/32 | 23/8748 |
| 11 | 1052+2048t | 125+243t | min(s,2) | j+r≤5 | 1/512 | 7/39366 |

Las dos primeras comparaciones están en [Orden](ORDEN.md). Para L=11 el cociente de H₄(v)+1 entre H₄(x)+1 es

    (3/2)^(j+r) · (126+243t)/(1053+2048t).

El segundo factor queda entre 243/2048 y 126/1053. Incluso el máximo da menos de uno con exponente 5 y el mínimo supera uno con exponente 6. El fallo exige k≥10−r. Como k≥i tiene masa 3^(1−i) para i≥1 y s≥i tiene masa 2^(−i), se obtiene la última columna por independencia de los módulos.

**Selección.** Mantener todo S fuera de las tres filas. Dentro de ellas exigir simultáneamente M o N, fallo de F y v≡0 mod 4. El teorema `Ruptura.reduccion_once` prueba que Collatz equivale a P para todos los seleccionados. En la inducción sobre H₄ se resuelven primero las entradas admitidas. Si el nuevo representante baja se usa la hipótesis de inducción. Si hay fusión se concluye directamente. Lo restante se pide en la selección. Al terminar, cualquier entrada sin marca de una de las filas se adelanta a una entrada ya admitida. En las filas 6 y 7 sale M y en la 11 sale N. La prueba formal usa la suficiencia de los umbrales. La inversa exacta y los conteos son pruebas escritas.

Fijados k,s en el fallo, k≥5. La admisión pesa 28/54=14/27 entre las unidades módulo 81, y la fusión pesa 1/2 por la parte impar de y+1 módulo cuatro. En las dos filas antiguas se añade 97/90699264 de S. En la 11 queda 49/544195584 de S en lugar de 1/512. La selección pasa de **3044401/3359232 a 492130711/544195584** de S. El ahorro neto es 1062251/544195584. Estas densidades miden preguntas suficientes para la reducción.

## Medir simultáneamente las dos precisiones

Contar con igual peso los restos de la unión de las tres filas módulo 2ʰ·3ᴶ para h≥14 y J≥13. El total es D(h,J)=49·2^(h−11)·3^(J−1). U(h,J) denota aquí la **fracción indecisa** sobre pertenencia a la selección. Para comparar, la selección antigua acepta por completo la fila 11. Así se conserva el denominador en los dos ensayos.

En una fila L normalizada a masa uno, sean p=2^(L+1−h), q=3^(1−J). Cuando la fusión es desconocida, s≥h−L−1 y el fallo de F equivale a k≥τ, con τ=7,5,8 respectivamente. Escribimos A=3^(1−τ).

La admisión está indecisa en la cola k≥J y también cuando k=J−d para d=1,2,3 y U(x)≡56 mod 3ᵈ. Cada uno de los cuatro conjuntos tiene masa q y en todos falla F. La parte **realmente admitida** dentro de ellos suma q·(14/27+1/27+1/9+1/3)=q. En cada conjunto siguen posibles ambos veredictos. El teorema chino del resto permite elegir las prolongaciones de la otra base independientemente.

| Qué falta | Masa en la fila | Número de restos |
|---|---:|---:|
| Sólo información binaria | p((14/27)A−q) | 28·3^(J−τ−3)−2 |
| Sólo información ternaria | 2q(1−p) | 2^(h+1−L)−4 |
| Ambas | 4pq | 8 |

Por tanto la masa indecisa de la fila es (14/27)Ap+2q+pq. Sumando **conteos** y dividiendo por D,

    D·U_anterior = 10·3^(J−7) + 3·2^(h−8),
    D·U_actual   = 868·3^(J−11) + 49·2^(h−10) + 6.

| h | J | D | Indecisas antes | Indecisas ahora |
|---:|---:|---:|---:|---:|
| 14 | 13 | 208324872 | 7482 | 8602 |
| 15 | 13 | 416649744 | 7674 | 9386 |
| 14 | 14 | 624974616 | 22062 | 24226 |
| 15 | 14 | 1249949232 | 22254 | 25010 |

El beneficio de una cifra binaria es U(h,J)−U(h+1,J). Restar el beneficio de esa misma cifra después de abrir una ternaria da

    U(h,J)−U(h+1,J)−U(h,J+1)+U(h+1,J+1).

Antes daba cero. Ahora da **2/D(h,J)** exactamente, porque sólo contribuye el término 6/D. La ganancia marginal disminuye al conocer la otra cifra. Es un efecto pequeño y de signo constante. Las 24 clases que necesitan ambas bases y este efecto sobre fracciones son magnitudes distintas. Aun con cuatro clases de ese tipo la primera selección daba diferencia cero.

[El control](control_ruptura.py) repite 35 cortes por capas y las 24 diferencias vecinas con fracciones. En el primero recorre físicamente las clases donde puede fallar F, y busca prolongaciones opuestas de cada indecisa. Las [capas binarias](ruptura_20261213.jsonl) y los [conteos mixtos](doble_20261213.jsonl) tienen poblaciones distintas. La [consulta](VARIACIONES.md) explica cómo combinarlos.

    python3 -B control_ruptura.py --hasta 15 --bits 20 --ternarias 17

En [Tres marcas y treinta intercambios](TRES_MARCAS.md) se separa el coste de admitir una marca nueva en todas las filas del beneficio de descartar la fila adicional. Queda abierta la suficiencia de una colección acotada de marcas para otros intercambios.

[La prueba con cinco marcas](HOJAS.md) mantiene las tres filas y aísla el coste de cambiar la admisión. El balance de hojas explica el signo de la diferencia mixta.
