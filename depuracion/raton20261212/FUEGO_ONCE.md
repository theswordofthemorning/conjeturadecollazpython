# La prueba de fuego de la familia 11

[Pregunta de Omar](MENSAJES_DE_OMAR.md#prueba-de-fuego-para-la-familia-11) · [Criterio de una familia](FAMILIA_ONCE.md) · [Barrera en Lean](BarreraOnce.lean) · [Encuentros en Lean](FuegoOnce.lean) · [Cálculo entero](fuego_once.py)

## Resultado

En los positivos usamos T(n)=n/2 en los pares y (3n+1)/2 en los impares, y la misma fórmula sobre enteros para estudiar posiciones negativas. Cada reloj cuenta pasos de T desde cero. Sea R(x)=9x+2, X_d=R^d(x) y 1≤d≤7. Para h en la tabla se escribe x=2^A t−h>0, con A≥0 y t≥1 enteros. Si t es impar, A=ν₂(x+h) es la longitud exacta del prefijo de paridades compartido con −h. Es suficiente suponer que se imitan al menos A pasos.

| Fase inicial −h | Encuentro con ambos relojes ≤A |
|---|---|
| −1 | Ninguno de los siete |
| −5, −7, −10 | Ninguno de los siete |
| −17, −25, −55, −41, −61, −91, −136, −68, −34 | Ninguno de los siete |
| −37 | Sólo d=1, desde los relojes (8,8) cuando A≥8 |
| −82 | Sólo d=1, desde los relojes (6,6) cuando A≥6 |

En las dos últimas filas, si A es menor que el umbral tampoco hay encuentro dentro del prefijo. Las trece primeras fases obligan a **max(i,j)>A**. Esta afirmación con relojes independientes tiene una demostración escrita con cálculo exhaustivo finito. Lean certifica la barrera equilibrada para todo tiempo, la exclusión física en los primeros A−33 pasos si A≥33 y las dos identidades excepcionales. Más abajo se distingue lo que aporta cada comprobación.

La tabla vale incluso sin imponer el resto 11. En la familia 11 se añade sólo

    t ≡ (11+h)·2^(−A) mod 15.

Se puede escoger t impar en esa clase para cada A. Por tanto las obstrucciones se dan dentro de la familia a alturas arbitrariamente grandes.

La [continuación en −7](DIRIGIR_SIETE.md) construye subprogresiones con encuentro tras cualquier prefijo, y [cuantifica las dos escalas de espera](DENSIDAD_SIETE.md).

La [retirada de trece fases](RETIRO_SIETE.md) permite omitir los imitadores profundos del criterio y prueba que el plazo sin cota reaparece en la familia conservada de −472.

## Qué pasa con los descensos anteriores

La [equivalencia de la familia 11](FAMILIA_ONCE.md) no fija plazo para los relojes. El tope 2^74 de su construcción acota una posición en la sucesión de candidatos. El [traslado de preguntas](OCHO_RELOJES.md#la-pregunta-que-baja) separa el plazo de los enlaces auxiliares del tiempo para reunir x con X_d. Un traslado corto podría coexistir con una espera larga.

Hay una comprobación más concreta. En la [doble V](FAMILIA_ONCE.md#una-v-que-se-puede-transportar), para la entrada mayor 3840u+1466 se tiene x≡2 módulo 8. También se tiene x≡2 módulo 8 en las progresiones A, B y C de [los ocho relojes](OCHO_RELOJES.md#las-tres-tablas) y en la [cadena de 65 pasos](CADENA_ONCE.md). Ninguna de las quince fases negativas tiene ese resto. **Esas entradas no cubren a los imitadores desde A=3.** La exploración de tramos variables que parten del mismo prefijo de 59 pasos tampoco los alcanza.

Incluso la elección general y=15⌊k/2⌋+11, x=15k+11, tropieza aquí. Si A≥L+16 el compañero de la mitad no permite los siete enlaces con plazo L, ni siquiera admitiendo cruces. Basta fallar el primer enlace, que exige x con y o con R(y).

En efecto y=2^(A−1)t+c con c=(11−h)/2 para h impar y c=−(h+4)/2 para h par. Los caminos desde c y R(c) entran a más tardar en 65 pasos en la unión de los tres ciclos negativos y el ciclo positivo 1,2. Sus magnitudes son ≤16 606 y las de la rama de −h son ≤136. Una coincidencia de relojes i,j≤L exigiría términos independientes iguales por reducción módulo 2^(A−1−L), que es al menos 32 768. Comparando pendientes se requiere i=j+1 y el mismo peso ajustado. La comprobación de los treinta casos en (66,65) lo descarta. Un acierto anterior persistiría y uno posterior exigiría el mismo acierto entonces, porque T permuta esa unión de ciclos. El [control de la mitad](fuego_once.py) comprueba esas cotas y pesos con enteros.

## Por qué hay que comprobar los desfases

Sea U(h)=−T(−h). Vale U(h)=h/2 en pares y (3h−1)/2 en impares. Poner b=(9^d(4h−1)+1)/4, de modo que R^d(−h)=−b. Escribir

    z_i = U^i(h),    s_i = número de salidas impares de h antes de i,
    y_j = U^j(b),    p_j = 2d + número de salidas impares de b antes de j.

Por inducción sobre el prefijo, para i,j≤A se tiene

    T^i(x)   = 2^(A−i)·3^s_i t − z_i,
    T^j(X_d) = 2^(A−j)·3^p_j t − y_j.

Cuando z_i=y_j la igualdad fuerza i=j y s_i=p_j por factorización única. Si los términos independientes son distintos, **puede quedar un valor aislado de t en una ecuación afín**. Es necesario excluirlo. Esta es la precaución que falta si se usa sólo la comparación de pendientes.

### Términos independientes iguales

A tiempo 176 todos los caminos negativos de estas 105 parejas han entrado en los ciclos. Los períodos son 1, 3 y 11. Basta comprobar si alguna vez coinciden sitio y peso ajustado hasta 176. La coincidencia persiste hacia adelante. Si surge más tarde, la inyectividad dentro de los ciclos fuerza la misma posición a tiempo 176 y la diferencia de pesos se conserva desde allí. [Lean, tabla y barrera](BarreraOnce.lean) verifica el argumento para las trece fases. En las excepciones

    T^8(2^8 v−37) = T^8(R(2^8 v−37)) = 243v−34,
    T^6(2^6 v−82) = T^6(R(2^6 v−82)) = 27v−34.

Se exigen entradas positivas. [Lean, excepcion37 y excepcion82](FuegoOnce.lean). Se comprueba además que el resto de saltos en esas dos fases no sirve dentro del prefijo.

### Términos independientes distintos

Sea m=max(i,j) y u=2^(A−m)t. Toda coincidencia daría

    [2^(m−i)·3^s_i − 2^(m−j)·3^p_j] u = z_i − y_j,    u≥1,   2^m u>h.

El máximo de las magnitudes negativas es 5 279 716 252, menor que 2^33 y que 3^21. Para garantizar la cota basta recorrer las entradas hasta los ciclos y una vuelta completa. En particular, si m+33≤A, la diferencia tendría que ser cero por divisibilidad binaria. [Lean, limites y prefijo](BarreraOnce.lean) certifica esta parte para las trece fases.

Para el intervalo restante se usa la misma ecuación con **cualquier u positivo**.

1. El factor 3^min(s_i,p_j) debe dividir la diferencia no nula. Al menos uno de los pesos es menor que 21.
2. En cada perfil, para todo índice l≥4608, la potencia tres del peso ajustado es mayor que 3^22·2^l. Se verifica en 4608,…,4618. A partir de ahí cada posición vuelve después de 1, 3 u 11 pasos con la razón 3^peso/2^l multiplicada respectivamente por 3/2, 9/8 o 2187/2048, todas mayores que 1.
3. Si m≥4608, el término correspondiente al reloj mayor excede 3^22·2^m. El otro no pasa de 3^20·2^m. La diferencia absoluta excede cualquier magnitud posible del lado derecho.
4. Quedan i,j<4608 con al menos un peso menor que 21. El [verificador](fuego_once.py) recorre 26 899 300 parejas para los quince inicios y siete saltos. Con diferencia no nula, 1 505 100 pasan la divisibilidad y 1708 pasan además la cota de tamaño con divisor no nulo. En ninguna el cociente es un entero u positivo con 2^m u>h.

El corte 4608 acota la comprobación del lema sobre prefijos negativos. Se deduce la afirmación para todo A,t. No es un plazo para resolver Collatz.

## De dónde salen los relojes que sí funcionan

Se gastan **A pasos en cada rama** para extraer la parte compartida con el camino negativo. Desde allí las dos entradas positivas son

    3^s_A t − z_A,        3^p_A t − y_A.

Sea m=min(s_A,p_A) y Z=3^m t. Queda reunir 3^(s_A−m) Z−z_A y 3^(p_A−m) Z−y_A. En las doce fases de la tabla siguiente se eligió un salto que vuelve al mismo ciclo negativo. Cuando se aumenta A en un período del ciclo, los dos pesos aumentan lo mismo. Las dos posiciones y la diferencia de pesos se repiten. Así se puede calcular una vez la parte restante para cada resto de A.

| −h | d | Primer A cubierto | Período en A | Máximo de pasos extra certificados |
|---|---:|---:|---:|---:|
| −1 | 3 | 17 | 1 | 18 |
| −5 | 6 | 150 | 3 | 13 |
| −10 | 3 | 29 | 3 | 8 |
| −17 | 5 | 71 | 11 | 11 |
| −25 | 4 | 89 | 11 | 13 |
| −55 | 1 | 22 | 11 | 10 |
| −41 | 2 | 35 | 11 | 11 |
| −61 | 2 | 38 | 11 | 11 |
| −91 | 2 | 18 | 11 | 10 |
| −136 | 1 | 55 | 11 | 11 |
| −68 | 1 | 54 | 11 | 11 |
| −34 | 2 | 53 | 11 | 11 |

Cada renglón vale para todo A desde el umbral, **en una progresión de t por cada A**. Las [106 fichas](FuegoOnce.lean) dan un par (l,v) para cada residuo. Se pide Z=v+2^l n, con n≥0. Se comprueban el encuentro de ambas posiciones en l pasos para Z=v y la igualdad de sus pesos ajustados, que extiende la fórmula a todo n. El reloj total certificado es A+l. No se afirma que sea el primer encuentro después de A.

Como 3^m es impar, la condición sobre Z especifica un único residuo impar de t módulo 2^l. Junto a la condición de la familia 11 se obtiene una progresión infinita módulo 15·2^l. Si hiciera falta se empieza lo bastante alto para que Z≥v. Cada ficha asegura así, entre los miembros con A exacto, una fracción 2^(1−l). La extensión por ciclos y las igualdades están formalizadas en imitar, visitante, repetir, correctas y encuentro. El argumento de existencia por congruencias es escrito.

**Ejemplo de −1.** A partir de A=17 el tercer salto deja 3^(A−6)t−1 y el origen deja 3^A t−1. Para Z=3^(A−6)t≡23913 módulo 2^18 las ramas 729Z−1 y Z−1 se unen en 18 pasos. En A=17, t=37611 se obtiene

    T^35(4929748991) = T^35(3593787014621) = 55584992.

**Ejemplo de −5.** Escribir A=150+3n+r. En los tres casos se usa d=6.

| r | Z | Dos entradas tras A | Condición suficiente | Relojes |
|---|---|---|---|---|
| 0 | 3^(95+2n)t | 243Z−5, Z−7 | Z≡3875 mod 4096 | A+12 |
| 1 | 3^(96+2n)t | 243Z−7, Z−10 | Z≡2461 mod 4096 | A+12 |
| 2 | 3^(96+2n)t | 729Z−10, Z−5 | Z≡7539 mod 8192 | A+13 |

Por ejemplo A=150, t=26089 da el encuentro en 162 pasos. Estas salidas no eliminan la necesidad de estudiar los otros residuos de t.

## La fase −7 exige más que A más una constante

**Proposición con relojes independientes.** Para todo entero L≥0, si A≥4752+330L y x=2^A t−7 con t≥1, ningún d entre 1 y 7 admite un encuentro con ambos relojes ≤A+L.

La razón está en los pesos. El origen recorre el ciclo de −5. Entre los siete candidatos, el segundo termina en el de −1 y los seis restantes en el de −17. Ninguno vuelve al ciclo de partida.

**Datos de un bloque.** Escribir A=132+33q+r, 0≤r<33. El [cálculo de los 33 residuos](evidencia_fuego_once.txt) para q=0 verifica que 3^peso>2^A en los ocho perfiles. Para el segundo salto s_A−p_A va de −47 a −36. Para los demás es al menos 1. Cada bloque extra de 33 pasos añade 22 impares al origen, 33 al segundo salto y 21 a los demás. La periodicidad desde 132 se verifica directamente al comparar los sitios 33 pasos después. Por tanto |s_A−p_A|≥q+1.

Si A≥4752+330L, entonces q≥140+10L. Se usan las desigualdades enteras 3^(21·140)>3^23·2^(33·140) y 3^210>6·2^330. En todos los perfiles se tiene

    3^(peso al tiempo A) > 2^A · 3^23 · 6^L.

**Control de cualquier desfase.** La exclusión anterior resuelve el caso en que ambos relojes son ≤A. En otro caso sea l=max(i,j)−A, con 1≤l≤L. Multiplicamos ambas posiciones por 2^l. Cada lado tiene forma

    2^(A+l−i) · 3^s_i · t + c_i

y análogamente para j,p_j. Ahora los pesos continúan con las paridades reales de cada entrada positiva después de A. En el reloj i≤A vale c_i=−2^l z_i. Para i=A+r, 0≤r≤l, el término independiente a escala 2^r parte de −z_A y se conserva en un paso par o cambia de c a 3c+2^r en un impar. Por inducción su magnitud es ≤3^r(M+1)−2^r, con M=5 279 716 252. Al ajustar a escala 2^l, ambas magnitudes son ≤3^l(M+1). La diferencia absoluta de constantes es menor que 3^(l+22).

Si las constantes son iguales, la igualdad de coeficientes obliga a i=j=A+l y s_i=p_j. La diferencia de pesos en A es mayor que L y puede cambiar a lo sumo una unidad por paso simultáneo. Imposible.

Si son distintas, 3^min(s_i,p_j) divide esa diferencia. El menor peso es ≤l+21. Su coeficiente es ≤2^(A+l)3^(l+21)=2^A·6^l·3^21. El lado con reloj máximo tiene coeficiente superior a 2^A·6^L·3^23. Por tanto es el otro lado. La diferencia de coeficientes, aun antes de multiplicar por t≥1, excede 3^(l+22). Tampoco puede haber encuentro.

Esto da una cota lineal explícita para la espera **adicional**. No optimizamos las constantes. La prueba es escrita, con los cálculos finitos en [Python](fuego_once.py).

El [margen adicional para −88 y −7](CUATRO_PUENTES.md#un-margen-adicional-para-88-y-7) mejora la condición para −7 si L>10.

## Qué queda abierto después de la salida

La propiedad x∼X_d equivale a T^A(x)∼T^A(X_d) porque cualquier encuentro se puede prolongar en ambas ramas. Fijados h, d y A, la [cota de Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) se aplica a los dos sitios de salida. Si el de peso menor se llama u, el otro es 3^g u+D, con g=|s_A−p_A| y |D|≤M(1+3^g). En el parámetro de la clase módulo 15 de t, u tiene pendiente impar. Exigir t impar cuesta a lo sumo un factor dos en la cota.

Por tanto, para B≥1, la densidad relativa de t admisibles que no han logrado una fusión equilibrada B pasos después de la salida es O((1+g)/√B). El parámetro uniforme se toma en progresiones binarias completas o en densidad natural con A fijo. En las doce fases de la tabla g es acotado para el salto elegido. En −7 se tiene g=O(1+A) y el margen para conseguir una proporción fija por esta vía es del orden de (1+A)² como cota suficiente. Ni la densidad uno ni las 106 progresiones resuelven la existencia para cada t.

En la fase −7 ya se puede escribir la pregunta pendiente para d=1 sin volver a calcular el prefijo. Si A=132+33q, con q≥0, los dos sitios de salida son

    3^(88+22q) t − 7,          3^(86+21q) t − 61.

Al escribir Z=3^(86+21q)t, la pareja es 3^(q+2)Z−7 y Z−61. Cada bloque de 33 pasos añade un nivel a la diferencia. Para ilustrar el tamaño que pueden tener los relojes, los siguientes encuentros se verifican por iteración directa, sin afirmar su minimalidad.

| A | t | i desde x | j desde R(x) | Sitio común |
|---:|---:|---:|---:|---:|
| 132 | 3 | 956 | 731 | 92 |
| 165 | 9 | 1095 | 973 | 35 |
| 5082 | 27 | 30746 | 29692 | 1793 |

En los tres casos x=2^A t−7 pertenece a la familia 11. Se pueden repetir con `ruta(x,i)[-1] == ruta(9*x+2,j)[-1]` del verificador. Queda abierta la existencia universal de una reunión, también para los residuos no cubiertos por los encuentros explícitos de las otras fases.

## Reproducción

Desde este directorio ejecutar `sh comprobar_ocho.sh`. El [guion](comprobar_ocho.sh) compila con Lean 4.32.2 en un directorio nuevo, muestra los axiomas y compara la [salida entera](evidencia_fuego_once.txt). Para repetir sólo el cálculo de esta nota se puede ejecutar

    python3 -B fuego_once.py --tope 4608 --vueltas 0 1 2 19 128

Se comparan las magnitudes negativas con una segunda implementación de T sobre enteros con signo. También se comprueban directamente 530 representantes positivos de las 106 fórmulas y los bordes de las dos excepciones. El cálculo finito que excluye los desfases, la cota de la mitad, la estimación de densidad y la espera adicional de −7 quedan fuera de Lean.
