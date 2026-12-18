# Primera fecha con algún socio en cada uno de los 6800 padres

18 de diciembre de 2026 · [Diez padres](../DIEZ_PADRES.md) · [Primeras visitas](PRIMERAS.md) · [Desfase](DESFASE_IMPAR.md) · [Contraste físico](CONTROL_PRIMERAS.md)

## C · Qué pregunta tiene respuesta exacta

Sea n=a+589824t, t entero no negativo, a en los 6800 de [Quince menos](../QUINCE_MENOS.md). En los impares S(x)=(3x+1)/2^v₂(3x+1). En T se divide al par por dos y se pasa del impar x a (3x+1)/2. Se sigue después de 1. Fijamos el ensayo del [desfase](DESFASE_IMPAR.md#4-una-variante-sobre-el-origen-y-una-cancelación-necesaria),

    E(n,d) ⇔ existe un impar positivo m<n con S^j m=S^(d+1)n,  0≤j≤3d+1.

El origen consume d+1 entradas impares de T y se espera al siguiente impar. Al visitante se le permite consumir como máximo 3d+1. El primer d≥0 para el que **algún t** del padre satisface E depende de a mod 9 y r=v₂(n+1). Sólo importan r hasta 6, de modo que el truncamiento es fijo en cada padre. En la primera fecha el conjunto de todos los t que sirven también tiene descripción exacta.

| a mod 9 | r | primer d | padres | progresiones por padre | fracción en t |
|---:|:---|---:|---:|---:|---:|
| 1 | cualquiera | 2 | 1360 | 1 | 1/9 |
| 3 | cualquiera | 3 | 1360 | 1 | 1/81 |
| 7 | cualquiera | 3 | 1360 | 1 | 1/81 |
| 0 | 2 o 3 | 3 | 528 | 1 | 1/81 |
| 0 | 4 | 4 | 262 | 6 | 8/243 |
| 0 | ≥5 | 4 | 570 | 1 | 1/243 |
| 6 | 2 | 2 | 264 | 1 | 1/9 |
| 6 | 3 | 3 | 264 | 3 | 11/81 |
| 6 | 4 | 4 | 262 | 10 | 40/243 |
| 6 | 5 | 5 | 206 | 33 | 383/2187 |
| 6 | ≥6 | 5 | 364 | 1 | 1/2187 |

Son 1624, 3512, 1094 y 570 padres por fecha. La [tabla de 59 filas](evidencia/soporte_impar.csv) usa la clave (x,d,r) donde x=a mod 9, el campo r vale cero cuando no hace falta subdividir la pareja (x,d) y en los otros casos se usa min(r,d+1). Una fila q,i pide

    n ≡ x+9i mod 3^(q+2).

Es una única progresión de t módulo 3^q porque 589824=9·2¹⁶. Dentro de cada tipo se eliminaron todos los refinamientos de una fila más corta. Las filas son disjuntas y por eso se suman los pesos 3^(−q). Las dos columnas racionales indican m=αn+β. La primera fecha y los conjuntos de restos se verifican por el núcleo de Lean. La traducción de la tabla a conteos y fórmulas explícitas se coteja en Python.

Para los diez padres elegidos previamente se aplica la primera fila. En el piloto el criterio en d=2 es exactamente t≡4 mod 9. En ningún caso se cubre el padre entero. La fracción media 94789/1858950 usa **sólo la primera fecha propia de cada padre**. Las progresiones están incluidas en controles más largos. No se suman a sus porcentajes.

## B · Prueba del corte y de las exclusiones

La formalización de [FechaImpar](lean/FechaImpar.lean) usa T y el peso w, número de entradas impares. En la definición Cita se exige que el sitio del origen sea impar y el peso d+1. Esto fija S^(d+1)n. Una fuente par se reduce a su parte impar sin gastar peso, por lo que permitir positivos conserva el ensayo.

Para cualquier m y cualquier longitud j, si w≤k,

    2^k (T^j m+1) ≤ 3^k (m+1).

Se multiplica el factor 3/2 en cada impar y el factor a lo sumo uno en cada par, completando si es necesario hasta k. En una familia n=N+Av, sitio y=Y+Bv, ningún m<n puede alcanzar y con ese presupuesto cuando

    2^k(Y+1)>3^k N,        2^k B≥3^k A.

En otro caso se verifica en el nodo que n≤y y se consideran las dos últimas operaciones posibles. La inversa par duplica las coordenadas del sitio y conserva k. La inversa impar consume uno, requiere y≡2 mod 3 y da (2y−1)/3. El verificador exige 3|B antes de resolver esta alternativa dentro de todo el nodo. El presupuesto k=0 sólo admite mitades. La recursión tiene además un límite de profundidad. Al agotarlo se rechaza la prueba. Por consiguiente una respuesta afirmativa prueba la exclusión para **cualquier** reloj T con el presupuesto indicado, aun si hay muchas mitades.

Se agrupan los padres por las d+1 brechas hasta el corte elegido y el resto módulo 9. Resultan 32 fichas. Si la suma de brechas es h, el inicio tiene progresión n₀+K v con K=18·2^h. Este módulo fija también la imparidad del sitio final. Cada padre que la usa tiene a≡n₀ mod K y K divide 589824. En cada ficha se certifican dos cosas.

1. En S^d n no hay visita con a lo sumo 3d−2 entradas impares desde un menor. Un éxito en cualquier fecha l<d se prolongaría hasta allí con a lo sumo 3l+1+d−l−1≤3d−2. La prolongación también vale al pasar de la fecha cero a la uno.
2. En S^(d+1)n hay visita de un menor en al menos una progresión v=v₀+pz con p≤2187, potencia de tres. La [prueba de traslado](lean/ReglaImpar.lean) resuelve la congruencia en la coordenada t de cualquier padre contenido en la ficha y prolonga el testigo a todos los z admisibles.

El [generador](control/fecha_impar.py) produce MuestraImpar.lean. El núcleo comprueba las 32 fichas y, directamente sobre QuinceMenos.pendientes, que cada a tiene una de la primera fecha indicada en la tabla. El teorema MuestraImpar.evidencia da la imposibilidad anterior y la progresión infinita.

Para comprobar la **totalidad** del soporte, [SoporteImpar](lean/SoporteImpar.lean) admite árboles con tres tipos de nodo. Una bifurcación separa v en 3u, 3u+1 y 3u+2. Una hoja afirmativa debe pertenecer a un resto declarado y exhibir un testigo afín que conserva paridades, igualdad y orden. Una hoja negativa ha de ser incompatible con todos los restos por el máximo común divisor y verificar la exclusión por inversión en el propio corte. [El segundo generador](control/soporte_impar.py) toma las filas del CSV y crea TodasImpares.lean. El teorema TodasImpares.todas certifica para cada a de los 6800 y **cada t** la equivalencia entre Cita y los restos de la lista correspondiente a su ficha.

## A · Otra derivación de los restos

Sea u=d+1 y g la palabra de brechas del origen, de suma h. Para una palabra w del visitante de longitud j y suma s, escribir

    y=(3^u n+A)/2^h,      m=(2^s y−B)/3^j.

Al agregar la brecha e al final de una palabra, el aditivo pasa de A a 3A+2^h y la suma aumenta en e. El [cálculo directo](control/fecha_impar.py) agrega brechas por la izquierda en la inversión, actualizando B a 2^e B+3^j. Se exige 2^s y≡B mod 3^j. Esta congruencia basta para invertir desde y impar positivo, por divisibilidad sucesiva.

Para el censo independiente basta enumerar las palabras con 3^j/2^s≥3^u/2^h. Si existiese un éxito, partir del último sitio de su visitante por debajo de n. En este ensayo el sitio final es ≥n en los casos anteriores a la primera fecha. Si y<n la palabra vacía es un testigo y se considera por separado. En los demás casos el primer salto desde ese último sitio sustituye 3m+1 por algo estrictamente menor que 3n. Los otros saltos desde sitios ≥n añaden a la razón de precios un factor a lo sumo (1+1/(3n))^(j−1). Para −6≤j−u≤10, si el precio relativo es <1 es a lo sumo 243/256. Y (243/256)(301/300)^15<1, así que la palabra resultante está en la enumeración si n≥100. Para 27 y 91 se contrasta directamente la búsqueda física.

En la primera fecha, al descartar identidades y visitantes mayores, quedan 1142 palabras en las 32 fichas. Se verifica en cada una que la pendiente es <1, el aditivo negativo y el primer visitante legal positivo. La igualdad se mantiene por traslación en la progresión resultante. Las 480 fórmulas distintas se reducen a 43 suficientes para los 59 restos sin solapamiento. Cada una de las 1142 llega antes o durante la reunión a n, Tn, 2n+1 o 3n+2. Como T(2n+1)=3n+2, se pueden usar sólo tres destinos para acreditar un encuentro sin especificar su fecha. Esto describe la lista de la **primera** fecha y no obliga a que todas las reuniones futuras usen los mismos destinos.

[Salida del conteo](evidencia/fecha_impar.txt) · [Axiomas](evidencia/axiomas_primeras.txt) · Reproducción con `bash comprobar.sh primeras`.
