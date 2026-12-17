# Perras, Gatas y Ratón · Vecinos con dos relojes en un lazo

17 de diciembre de 2026 · C234, B225 y A224 · [Una clase](UNA_CLASE.md) · [Banda](TECHO_LAZO.md) · [Control](evidencia_vecinas_lazo.txt)

Para x positivo, T(x)=x/2 si es par y (3x+1)/2 si es impar. Continuar después de 1. Escribir x∼y si Tⁱ(x)=Tʲ(y) para algunos i,j≥0 **independientes**. La transitividad resulta de avanzar por la cola común. Es la misma pregunta de convergencia a 1 que para el mapa clásico.

## Tres reducciones

En cada fila por separado, **Collatz equivale a que se reúnan todos los pares de la fila**. Son enteros consecutivos, con t≥0.

| q | s−1, s | u | Hojas | Pasos certificados |
|---|---|---|---:|---:|
| 72t+11 | 288t+42, 288t+43 | 27t+4 | 177 | 4358 |
| 72t+59 | 288t+234, 288t+235 | 27t+22 | 170 | 3583 |
| 24t+19 | 96t+74, 96t+75 | 9t+7 | 91 | 1489 |

En las dos primeras filas se ha restringido la pareja original 48k+42,48k+43 a k=6t y k=6t+4. La tercera usa otro resto. En particular basta demostrar u∼9u+1 para todo u≡7 mod 9.

En efecto, s=4q−1 y T(s−1)=2q−1. Poner g(a)=[2a−1] para ∼. El par pregunta exactamente g(q)=g(2q). Eso traduce la [reducción anterior](UNA_CLASE.md) para q≡11 mod 12. Para verificar las tres restricciones se usan las identidades de Ratón

    g(4a−1)=g(a),    g(2a)=g(3a),    g(4a+1)=g(3a+1).

Para cada fila, los [caminos](caminos_lazos_20261217.txt) autorizan además g(q)=g(2q)=g(3q) en esa sola fila. Las cifras 0 a 9 son las de [Una clase](UNA_CLASE.md#por-qué-basta-una-clase). Cada hoja lleva todo índice av+b>1, v≥0, a otro menor y positivo. Las particiones (2a,b),(2a,b+a) cubren todos los restos. Por inducción fuerte g es constante y cada par positivo se reduce a un impar. La necesidad se obtiene por reunión en 1. [VecinasLazo](VecinasLazo.lean) comprueba la traducción y [el generador](tablas_lazos.py) produce las pruebas de las tres tablas mediante el núcleo de Lean.

## El mismo rebote

Se tiene 8u=3q−1. Estas son las órbitas hasta el primer descenso del derecho.

| Fecha | Izquierda | Derecha |
|---:|---:|---:|
| 0 | 4q−2 | 4q−1 |
| 1 | 2q−1 | 6q−1 |
| 2 | 8u | 9q−1 |
| 3 | 4u | 12u+1 |
| 4 | 2u | 18u+2 |
| 5 | u | 9u+1 |

El lado izquierdo baja en un paso. El derecho permanece por encima del origen en 1…4 y baja en 5. Los pasos mixtos primero y cuarto dan el caso de [Perras](../../teoremadeperras.txt) que desemboca en el rebote de [Gatas](../../teoremadegatas.txt) con w=2u. Sigue la rama P2 de [Chanchitos](../../teoremadelos3chanchitos.txt). Los pesos en el paso 5 son 1 y 3. La reducción admite cualesquiera fechas y pesos de encuentro.

## Qué hace el lazo

En la [red P,D,R,V](DETECTOR_TECHO.md) el techo cobra la mayor etiqueta de un vértice. Sea H(s) el menor techo para conectar s con **algún** positivo menor. Aquí y en las dos notas siguientes se reserva J(q) para la conexión concreta de s−1 y s, con infinito si falta. H se usa en el sentido de [Precio mínimo](PRECIO_MINIMO.md).

Para n=⌊q/4⌋, s=16n+11 es la propia fuente, el precio c=24n+17=6q−1 coincide con T(s) y se tiene H(s)=c. En efecto n es 18t+2, 18t+14 o 6t+4. Satisface la condición de [Dos precios](DOS_PRECIOS.md) y 18n+13≡1 mod 4 admite D. La pérdida en c corresponde al mismo s. Por tanto la flecha del [emparejamiento](EMPAREJAR_FUENTE.md) es s→s. El lazo pertenece al emparejamiento de fuentes y pérdidas. No implica periodicidad de T. A la fecha 4 aparecen a la derecha la marca 27n+20 y a la izquierda 3n+2.

[LazoFuente.localiza y restringir](LazoFuente.lean) certifican también que en la progresión original basta pedir la reunión donde la flecha es un lazo. Lo garantizan ya los k=6t. Queda abierta la reunión universal en cada fila. [La comparación de precios](DOBLE_LAZO.md) muestra por qué el descenso temprano deja una dificultad adicional.
