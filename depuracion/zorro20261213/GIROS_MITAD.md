# Ratón, Leonas, Cigarras y Vicuñas · Dos rotaciones y todos los átomos hasta dos

17 de diciembre de 2026 · C232, B223 y A222 · [Dos recorridos](PRECIO_MITAD.md) · [Evidencia](evidencia_giros_mitad.txt)

Usar el mapa T en los positivos, x/2 en pares y (3x+1)/2 en impares. En la red P,D,R,V asociada, H(m) es el primer techo que conecta el terminal m>1 con un entero menor. Escribir λ para la [ley límite](RAZON_PRECIO.md) de H(m)/m en activaciones de precio c=24n+17 hasta M sin cierre, P para la de terminales hasta X. Los índices empiezan en cero.

**Resultado.** Los átomos por debajo de dos forman dos sucesiones infinitas de racionales, cada una estrictamente creciente hacia dos. Cada masa individual es racional y se obtiene con un cálculo finito. Ninguna de las dos leyes tiene átomo en 2. Las masas totales cumplen

    0,73161562974173484661688191 < λ([1,2)) < 0,73161562974173484661688192,
    0,53509966739368295051837713 < P([1,2)) < 0,53509966739368295051837714.

## Las dos reglas

Dividir las cifras de los [dos recorridos](PRECIO_MITAD.md) por c. En el límite son independientes y se obtienen con la tabla siguiente. Iniciar la izquierda en s=2/3 y la derecha en s=3/4. Al parar con éxito devolver la menor posición s visitada, incluida la actual. Al continuar sustituir s por la posición siguiente. Con la probabilidad restante se devuelve cero por escape. Las probabilidades de la tabla se condicionan a haber llegado al paso.

| Rama | Posición s | Siguiente | Continuar | Éxito |
|---|---|---|---:|---:|
| Izquierda | s<3/4 | 4s/3 | 1/3 | 1/3 |
| Izquierda | s>3/4 | 2s/3 | 1/3 | 2/3 |
| Derecha | s>2/3 | 3s/4 | 1/4 | 1/4 |
| Derecha | s<2/3 | 9s/8 | 1/8 | 1/8 |

Para el máximo positivo z de las dos respuestas asignar a q=1/z la probabilidad respectiva en λ y multiplicarla por q/2 para P. El caso z=0 queda fuera de [1,2). La probabilidad pendiente tras h posiciones por rama es a lo sumo 3^(−h)+4^(−h). Para P el mismo margen basta porque q/2≤1.

## Deducción de las transiciones

Fijar un número finito de pasos. Con L=c−1 se trabaja por encima de L/2. En ambas ramas las posiciones enteras x son afines en n en cada progresión y x/c→s. Ninguna comparación de la tabla empata. En la izquierda s tiene una potencia de tres en el denominador reducido y en la derecha una potencia de dos. Por ello en cada paso el lado correcto de la comparación se estabiliza.

**Izquierda.** [GiroIzquierdo](GiroIzquierdo.lean) certifica la marcha hacia atrás. En x=16n+11 se empieza vivo. Si x es 0 módulo 3 se acaba. Para x≡1 se puede ir a (4x−1)/3 si 4x≤3L+1 y en otro caso se acaba. Para x≡2 se pasa a (2x−1)/3, que sigue vivo si 4x>3L+2 y cae hasta la mitad o menos en otro caso. Como L es múltiplo de cuatro, las dos fronteras dan la misma partición.

A cada profundidad j se llega por una sola clase de n módulo 3ʲ. En ella x recorre una progresión de paso potencia de dos. Al seleccionar una de las tres clases y dividir por tres, el nuevo paso es otra potencia de dos. Se prueba por inducción desde el paso 16. Cada clase tiene así probabilidad condicional 1/3.

**Derecha.** Observar sólo x=18n+13 y los vértices obtenidos después de D. Siempre son impares en la mitad superior. Las reglas exactas están en [GiroDerecho](GiroDerecho.lean). Sea r=v₂(x+1). Se exige F(x)=3ʳ(x+1)/2ʳ congruente con 3 módulo 4. Si falla se escapa por V.

- Si 3x+1>2L se termina con éxito para r≥2 y F correcto. Sólo se continúa para r=1 y F correcto, es decir x≡1 módulo 8. Se va a (3x+1)/4.
- Si 3x+1≤2L, r=1 da escape por D. Con r≥2 y F correcto se pasa a y=(3x+1)/2>x, donde F(y)=F(x). Se acaba allí si r≥3. Para r=2 y F correcto, es decir x≡11 módulo 16, se continúa por D a (9x+5)/8. Omitir el intermedio y no altera el mínimo.

La primera progresión tiene paso 18. En cada continuación el paso de x es dos veces una potencia de tres. La clase 1 módulo 8 divide los índices restantes por cuatro y el nuevo paso se multiplica por tres. La clase 11 módulo 16 divide los índices restantes por ocho y el nuevo paso se multiplica por nueve. Resulta siempre una progresión que recorre los impares uniformemente en cada módulo binario. Para r fijo, F correcto ocupa la mitad de la clase de valoración r y tiene probabilidad 2^(−r−1). Sumar desde r=2 o r=3 da 1/4 o 1/8.

Las restricciones de la izquierda son ternarias y las de la derecha binarias. Truncar primero las valoraciones y aplicar el teorema chino, después eliminar la truncación por la cola geométrica. Esto da independencia para cualquier par de profundidades fijas. La probabilidad de no decidir entonces tiende a cero con la profundidad.

## Frontera y soporte

Cuando se devuelve cero en una rama, hay un camino a un valor de razón límite estrictamente menor que 1/2. A la izquierda es la bajada de razón 2s/3 con s<3/4. A la derecha es la de razón 3s/4 con s<2/3 o V de razón s/2 con s≤3/4. En una parada con éxito el mínimo tiene razón límite estrictamente mayor que 1/2. A cada profundidad fija hay un margen positivo para todos estos casos. Como la masa pendiente tiende a cero, no se concentra masa en 2. Los cierres son o(M) por la [suma de períodos](SUMA_PERIODOS.md).

Al continuar indefinidamente, la posición izquierda en (1/2,1) se multiplica por 4/3 reduciendo por un factor dos cuando es preciso. En coordenada log₂(2s) es rotación de ángulo log₂(4/3) módulo 1. La derecha en (1/2,3/4] se multiplica por 9/8 reduciendo por 3/2 cuando es preciso. La coordenada log en base 3/2 de 2s gira por log en base 3/2 de 9/8. Ambos ángulos son irracionales por factorización única. Para ver la densidad basta tomar dos entre N+1 múltiplos en una misma de N partes iguales. La diferencia positiva de índices da un paso de distancia a cero inferior a 1/N en un sentido u otro. Repetirlo hasta completar una vuelta aproxima cada punto a menos de 1/N. Lo mismo vale desde cualquier índice.

Por ello los sucesivos mínimos estrictos de cada rotación tienden a 1/2. Las posiciones de ramas distintas son disjuntas porque los exponentes de 2 y 3 tienen signos contrarios. Cada récord se realiza con masa positiva, pues se puede parar allí y hacer escapar enseguida la otra rama. Todos los átomos son los inversos de estos récords. Para q<2 dado, seguir ambas órbitas hasta que cada mínimo sea estrictamente menor que 1/q. Lo que quede después ya no afecta a la masa en q. Esto demuestra la racionalidad y la terminación del cálculo individual.

Las probabilidades de éxito de cada rama por separado son irracionales. En la izquierda la expansión ternaria tiene dígitos 1 y 2 según el lado visitado. En la derecha la expansión binaria tiene unos en las sumas parciales positivas de los incrementos 2 y 3 según el lado. Ninguna codificación de lados puede ser eventualmente periódica. Una traslación por el supuesto período preservaría el intervalo de un lado en una órbita densa y, por tanto, preservaría su clausura, imposible para una rotación irracional. No se infiere irracionalidad del total combinado.

## Valores y control

| q | λ(q) | P(q) |
|---:|---:|---:|
| 4/3 | 1/4 | 1/6 |
| 3/2 | 5/12 | 5/16 |
| 27/16 | 5/108 | 5/128 |
| 16/9 | 1147/82944 | 1147/93312 |
| 4096/2187 | 1147/21233664 | 1147/22674816 |
| 243/128 | 53824827419/11284439629824 | 53824827419/11888133931008 |
| 129140163/67108864 | 53824827419/5997013881313296384 | 53824827419/6232805962420322304 |

[giros_mitad.py](giros_mitad.py) suma con fracciones y acota la masa pendiente. Los intervalos iniciales usan 74 pasos de cada lado con redondeo hacia fuera. El [control](control_giros_mitad.py) reconstruye las progresiones por composición afín, comprueba las clases y fabrica índices por congruencias para los récords. Por ejemplo n=2025082566 da m=24632535655, c=48601981601, con razón de pendientes 1048576/531441. Las leyes de probabilidades y la parte de rotaciones son pruebas escritas.

    python3 -B giros_mitad.py --pasos 74 --cifras 26 --atomos 16/9 4096/2187 243/128
