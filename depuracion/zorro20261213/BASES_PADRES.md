# Ratón y Leonas · El camino de cada número base

## C275. Pregunta y unidad

Para cada resto r de los 6800 [padres pendientes](QUINCE_MENOS.md),
separar la llegada a 1 de r de lo que puede trasladarse a toda una rama
que contenga a r. El mapa clásico usa n/2 o 3n+1. El atajo T usa n/2 o
(3n+1)/2. Se cuenta desde el origen en tiempo cero. Para medir la llegada
a 1 nos detenemos en su primera visita. En las identidades de iterados
se sigue aplicando el mapa. La familia es n = r + 589824 t, t ≥ 0 entero.

## B266. Qué se hereda

Sea d el primer índice con Tᵈ(r)<r y w el peso impar en las d entradas.
Se tiene 3ʷr ≤ 2ᵈTᵈ(r), pues en el impar se añade uno antes de dividir.
Luego 3ʷ<2ᵈ. Por el traslado de [Reinicios](Reinicios.lean) para
cualquier b natural

    Tᵈ(r+2ᵈb) = Tᵈ(r)+3ʷb < r+2ᵈb.

En las 6800 bases d≥18. Dentro del padre se obtiene esa misma palabra
exactamente si 2^(d−16) divide t. La suficiencia se ve con b=9t/2^(d−16).
Para la necesidad, si dos orígenes coinciden en d paridades, su diferencia
multiplicada por 3ʷ es divisible por 2ᵈ. En la base elegida, d=20, w=12,

    T²⁰(212383+9437184u)=107641+4782969u.

[Lean](BasesPadres.lean) verifica el ejemplo, la extensión y la existencia
de un descenso antes de acabar 167 pasos en cada base. Junto al certificado
exterior, la inducción fuerte da llegada a 1 en el mapa clásico para todo
1 ≤ n < 589824. Así queda probada la llegada de cada base. La llegada de
un origen arbitrario de la subprogresión aún depende de su destino.

## A265. Bordes y tiempos

La mayor primera bajada está en 401151 con d=167. El mayor tiempo a 1
es de 230631, con 278 pasos de T o 442 del mapa clásico. Las ramas por
copia hasta la primera bajada suman en promedio el 3,337801461 % de los
parámetros dentro de los 6800 padres, con igual peso por padre. Para el
piloto van de 1/134217728 a 1/4. Se superponen con las reglas previas,
sin aportar ningún padre completo.

[Verificación independiente de ambos relojes](control_bases_padres.py) con
`python3 -B control_bases_padres.py --reloj`. También se comprueban dos
términos de la rama y el vecino a medio incremento que cambia el último bit.
[Medición](evidencia_bases_padres.txt) y [axiomas](evidencia_lean_bases_padres.txt).
Para Lean 4.32.2 usar los módulos de [Quince menos](QuinceMenos.lean) y
`lean -s 131072 BasesPadres.lean`. El máximo de llegadas y el primer
índice de cada descenso se comprobaron por cálculo. La prueba formal
usa existencia de un descenso sin imponer minimalidad.

La pregunta siguiente pide [reunión con la base](IDENTIDAD_BASE.md)
para todo t en el padre de 212383.
