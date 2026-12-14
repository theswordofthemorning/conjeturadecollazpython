# Palomas, Lobas y Leonas · Dos entradas a distancia siete

[Recorrido](RECORRIDO.md) · [Presupuesto](COSTE.md) · [Control](control_umbral.py) · [Tablas y testigos](evidencia_umbral.txt) · [Altura](ALTURA_VECINAS.md) · [Ternas de fechas](TERNAS.md) · [Crecimiento](TASA_SIETE.md)

Usar los vecinos (n,n+1) con n impar positivo, el atajo T y el reloj común de [Cajas](CAJAS.md). En i pasos los pesos p,q cuentan las entradas impares. Si k=|p−q|>0 el sitio de mayor peso vale 3ᵏ veces el de menor peso más c. A pesos iguales c es la distancia absoluta. Se busca primera fusión equilibrada sin retorno previo a vecinos con pesos iguales. Un paso 00 tiene dos entradas pares. F exige 3ᵖ≥2ⁱ hasta la fusión, equivalente a evitar el descenso del izquierdo en toda la clase binaria de la palabra.

## Dos prefijos obligatorios

Fijar k≤2. Las dos primeras columnas varían la cota sobre |c| y el máximo de pasos 00. En cada caso **todas** las fusiones con F empiezan por la fila indicada. En j, ambos pesos son m y la pareja es (z+3ᵐu,z+7+3ᵐu) cuando n=r+2ʲu.

| Cota | Presupuesto | j | m | r | z | 00 que quedan |
|---:|---:|---:|---:|---:|---:|---:|
| 20 | 6 | 27 | 18 | 119430139 | 344736013 | 2 |
| 29 | 4 | 16 | 11 | 15355 | 41512 | 2 |

Después de esos prefijos quedan exactamente los mismos **23 estados** y transiciones si se conserva sólo la posibilidad de alcanzar el destino. Las dos entradas llegan con pendientes S₂₀=3¹⁸/2²⁷ y S₂₉=3¹¹/2¹⁶. La primera es 2187/2048 veces la segunda. La razón coincide con el multiplicador de once pasos de −17. Esto por sí solo no identifica las paridades con las de ese ciclo.

Para cada palabra de continuación que llega desde la segunda entrada conservando F, existe una clase desde la primera con la misma continuación que también conserva F. Ambos lados tienen pendientes multiplicadas por la misma razón. Por eso controlar el máximo favorece a la otra entrada. En los primeros once pasos de 011011100101 ya se llega por debajo de uno sólo en la segunda. La última cifra devuelve el estado (1,11) con el izquierdo de menor peso y pendiente suficiente en la primera para continuar.

## Certificado de los prefijos

Las [clausuras inversas](control_coste.py) incorporan como tercera coordenada d los pasos 00 que aún son necesarios. Al distinguir si el izquierdo tiene mayor peso, o mayor sitio en un empate, se obtienen 667 y 499 estados respectivamente, contando una vez el destino. Los padres de 00 aumentan d en uno. Sólo se guarda la igualdad equilibrada final y se excluyen los retornos a vecinos. Las ramas se etiquetan con la paridad izquierda a, con factor f=3ᵃ/2. En [la tabla](evidencia_umbral.txt), True significa que el izquierdo es el lado mayor según esa convención.

Para cada estado e se calcula la **pendiente mínima de entrada** Q(e) que permite acabar sin bajar de uno. El control comprueba dos certificados.

1. Q vale uno al final y es al menos uno en cada nodo. Para cada flecha e→w se tiene Q(e)≤max(1,Q(w)/f). Así toda continuación admisible requiere al menos Q(e), por inducción hacia atrás desde la llegada.
2. Desde cada e se conserva una palabra que llega al final partiendo de Q(e) sin bajar de uno. Se comprueba toda la palabra. En presencia de ciclos elegir sucesivamente cualquier flecha que dé igualdad podría no terminar.

El primer paso lleva a (1,−1) con el izquierdo de mayor peso y pendiente 3/2. Entre todos los valores iniciales de d sólo el presupuesto completo satisface la cota. En cada paso hasta el j declarado, sólo una flecha cumple fS≥Q(w). Las paridades forzadas son 110110110101101101011101110 y 1101101101011110. El [control](control_umbral.py) recupera r bit a bit y comprueba físicamente la llegada. Al explorar desde (0,7,2) con el izquierdo menor, el grafo de continuaciones y los umbrales coinciden nodo por nodo en ambas cajas.

Cada palabra fija un único resto del parámetro libre u módulo 2ʰ para h pasos más, porque su coeficiente en el sitio izquierdo es impar. Al pasar de una entrada a la otra cambia ese resto. Si ambas realizan la misma palabra hasta el final con s impares izquierdos, la diferencia de los sitios de llegada tiene **valoración ternaria exactamente s+3**. En efecto, los sitios izquierdos de entrada difieren en

    344736013 − 41512 + 3¹⁸u − 3¹¹v = 27·12766463 + 3¹⁸u − 3¹¹v.

La diferencia se multiplica por 3ˢ/2ʰ y 3∤12766463. Los sitios finales no coinciden entre sí aun compartiendo la palabra. La verificación física de todas las palabras hasta h=40 comprueba esta separación.

## Qué queda de Palomas y Lobas

En el grafo común, 20 estados tienen d=2. Hay una única salida a (1,2,1), un posible bucle 11 allí, el paso 00 a (1,1,0) y la última entrada mixta a la fusión. Por la [identidad de Palomas](../../minorizacion.py) basta contar las palabras que alcanzan el penúltimo estado y admiten el paso final. El [principio de Lobas](../../matriztransferencia.py) permite dos continuaciones inmediatas sin fusión en k≥2 en el grafo completo. Al exigir que todavía se pueda alcanzar el destino dentro de las restricciones, en cada estado k=2 de estas dos familias queda una sola flecha. No se infiere una tasa global de un grafo truncado.

Un resultado adicional admite **cualquier cota anterior** sobre |c|. Si k nunca supera dos, después de la tercera división compartida contando desde el final sólo quedan dos. La inversión desde la fusión con presupuesto dos se cierra sin cota sobre c, con 57 estados antes de orientar, 113 después. Desde la salida de aquella división los máximos de |c| a los tiempos relativos 0,1,2,3,4,5 y posteriores están acotados por

    41, 29, 29, 20, 20, 19, 19, …

Se toman todos los estados con d=2 y se aplican las flechas admisibles hasta estabilizar el conjunto de posibles estados. Hacia el final hay 49 estados en el conjunto estable. Con n=85985504888804563963, la tercera división contando desde el final acaba en 60. Hasta la fusión en 68 aparecen c=41,19,29,13,20,10,5,1,0. Con n=6176987259330145676057595 el corte es 19, aparece −19 en 41 y la fusión en 83. Ambos conservan F. Así son óptimos el límite al entrar, el instante a partir del cual basta 19 y ese límite uniforme posterior al quinto paso.

## Tablero común

El [lote](siete_20261214.jsonl) toma como población a plazo h todas las continuaciones del grafo que llegan en exactamente h pasos adicionales, con pesos iguales. Se parte de los dos prefijos forzados incluso cuando se mide el fallo de F. El plazo total es H=j+h. C pide ambas pendientes ≤16 o ambas ≤18 en todo prefijo. Con techo 16 la intersección es siempre vacía por [Altura de vecinas](ALTURA_VECINAS.md). Si todas las pendientes están por debajo del techo, para levantamientos suficientemente grandes los sitios también quedan por debajo de 16n. Ninguna pendiente puede ser exactamente 16.

| h | Total | F con 20 | F con 29 | Ambas con 20 y techo 18 | Ambas con 29 y techo 18 |
|---:|---:|---:|---:|---:|---:|
| 34 | 464 | 1 | 0 | 1 | 0 |
| 37 | 1031 | 2 | 1 | 0 | 1 |
| 64 | 1321585 | 18001 | 10050 | 0 | 2435 |
| 100 | 18319330343 | 287687984 | 154361457 | 8893773 | 0 |

La programación dinámica agrupa por estado, peso izquierdo acumulado y seis indicadores de control. [Otro programa](control_altura.py) abre bits desde el origen sin conocer las entradas forzadas y coteja todas las cifras de F y de la intersección con techo 18 hasta H=90. A partir de la tabla obligatoria, [las ternas](TERNAS.md) explican por qué pueden alternarse los ceros al comparar dos plazos totales distintos.

    python3 -B control_umbral.py --hasta 172 --salida /tmp/siete_20261214.jsonl
    python3 -B control_altura.py --hasta 220 --tabla /tmp/siete_20261214.jsonl

Estos resultados son argumentos escritos con controles exactos. La formalización de las cotas generales de altura es independiente del grafo.
