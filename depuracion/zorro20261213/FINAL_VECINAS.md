# Gatas, Camaleonas y Ratón · El final común y la primera visita

14 de diciembre de 2026 · [Franjas y notación](FRANJAS.md) · [Censo](evidencia_picos.txt) · [Tabla de SQLite](VARIACIONES.md)

Usamos el atajo T y los pesos de [Franjas](FRANJAS.md). Hasta el primer encuentro H de n y n+1 a reloj común exigimos xᵢ≥n, 2 max(xᵢ,yᵢ)≤17n y en H igualdad de pesos. Siempre n≥1. El pico se mide sobre los dos recorridos completos hasta H.

## Lo que vale a cualquier plazo

[Franjas.ultimas](UltimasVecinas.lean) certifica H≥22 y las siguientes entradas en H−22,…,H−1, de izquierda a derecha en el tiempo. El 1 indica impar.

| Origen | Cinco vueltas | Siete entradas finales |
|---|---|---|
| n | 110 110 110 110 110 | 1001101 |
| n+1 | 011 011 011 011 011 | 0011100 |

Son dos fases del ciclo negativo de −5. [El cálculo](control_final.py) parte de 56 envolventes que contienen los estados aún posibles. Lean comprueba que cada paso queda cubierto o cae en una franja excluida. Desde (1,0) se invierten las transiciones admitiendo todos los intervalos compatibles con el estado objetivo. Hay una sola posibilidad en cada uno de los 22 pasos. [Las tablas](FinalDatos.lean) y los lemas `retro` y `finalDesde` dan la información intermedia usada en esta lectura.

A 22 pasos de la fusión se tiene y=3x+5 y 735n≤500x≤788n. En cada vuelta de tres pasos, x'=(9x+5)/8 e y'=3x'+5. Se conserva la distancia y x+5 se multiplica por 9/8. A cinco pasos del final se vuelve a y=x+1 con p=q y x≥2n. Que sea el **primer** retorno positivo sólo se ha comprobado en el censo siguiente. A distancia 23 [quedan dos opciones](evidencia_final.txt) y ambas se realizan.

## Qué se midió hasta H=107

[Dos conteos](control_picos.py) coinciden. Cada fila cuenta clases módulo 2^H de primera fusión con las condiciones anteriores. Dentro de cada H tienen el mismo peso. La suma de cantidades entre plazos cuenta clases de distintos módulos y carece de interpretación como densidad.

| H | Clases | Pasos del primer pico | Primera visita certificada | Primer retorno positivo |
|---:|---:|---|---|---:|
| 80 | 6 | 73 | 28 | 75 |
| 88 | 46 | 16 o 54 | 28 | 83 |
| 107 | 6077 | 35, 54, 73 o 100 | 26, 28, 33, 45, 47 o 66 | 102 |

Los demás plazos hasta 107 dan cero. En 24 clases de H=88 se toca la recta óptima. En las 6129 clases la visita precede al retorno. Precede también al pico en 6011 y lo sigue en 118. La entrada izquierda en H−23 es par en 4766 e impar en 1363. Estas cuentas son finitas.

**Fórmula.** Al paso i se trabaja sobre todo el prefijo n=r+2ⁱt. Se busca una progresión m=m₀+2ʲ3ᵃt con 0<m₀<r y 2ʲ3ᵃ≤2ⁱ tal que Tʲ(m)=Tⁱ(n), 0≤j≤min(i,12). Se invierte desde xᵢ por duplicación o por (2x−1)/3 cuando vale en toda la clase. La primera visita corresponde a esta regla. Para los 52 casos de H=80 u 88 y otros 5844 de H=107 sirve a i=28

    T²⁸(253647867 + 2²⁸t) = T⁴(216935259 + 229582512t) = 366078251 + 3¹⁸t.

**Copa.** Se marca la primera fecha del máximo físico hasta H. Se conoce retrospectivamente. [El lote](picos_20261214.jsonl) cuenta por plazo i cuántas clases ya tienen visita, pico o ambas cosas. Aquí alcanzar el pico no resuelve la pregunta de Ratón.

## Exhaustividad del corte

Para H≤107 el suelo físico obliga a 3^p≥2ⁱ. En efecto n≥1989627 por el prefijo, y xᵢ/n≤(3^p/2ⁱ)(1+1/(3n))ⁱ por el suelo anterior. Para cada i, `piso` verifica con enteros que incluso la mayor potencia de tres inferior a 2ⁱ da un límite menor que uno. El techo físico acota ambas pendientes por 17/2. Las franjas excluyen z≥5 y c≥29 antes del encuentro.

Un conteo extiende las dos cifras posibles de un representante por (p,q,c). A iguales pesos y distancia, las dos extensiones dan las mismas opciones de paridad, quizá en orden inverso. El otro recorre las palabras por la fórmula de transición y recupera los orígenes. Se verifica cada representante mínimo y cada pendiente. Por [levantamiento afín](Reinicios.lean), suelo y techo valen en toda la clase. La comparación de los máximos físicos y de pendientes fija la misma primera fecha del pico en todos los levantamientos.

Reproducir con `python3 -B control_picos.py --hasta 107 --salida /tmp/picos_20261214.jsonl` y los [controles de Lean](FRANJAS.md#reproducción). [Cuatro pasos antes del retorno](VISITA_CUATRO.md) certifica ahora la visita para H arbitrario. El orden respecto al pico sigue siendo una medición finita.
