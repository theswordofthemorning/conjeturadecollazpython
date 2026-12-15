# Ratón y Leonas · Cuántos siguen sin bajar y ya tienen enlace

15 de diciembre de 2026 · [Plazo común](ENLACE_PREVIO.md) · [Cota para todo horizonte](RECUPERA_FRACCION.md) · [Cruce por corte](cruce_en_pie_20261215.jsonl)

**En el paso 25 se mantienen arriba 1 967 140 clases. Entre ellas, 357 070 ya tienen visita afín de un menor, el 18,15173 %.** En cada padre hay al menos una. La [pregunta anterior](ENLACE_PREVIO.md) contaba los padres que tenían algún enlace, con resultado 6800 de 6800. Aquí se cuentan las clases del mismo tamaño dentro de los padres.

## Población y condición

Usamos los enteros positivos y T(x)=x/2 si x es par, (3x+1)/2 si es impar, continuando tras 1. En n=r+589824t se toma r de los 6800 padres de [QuinceMenos](QuinceMenos.lean). El peso wᵢ cuenta las entradas impares entre los tiempos 0 e i−1. A tiempo H≥16 hay 2^(H−16) restos de t por padre. Cada uno pesa lo mismo.

Se conservan los restos con 3 elevado a wᵢ al menos 2ⁱ para **todo** i≤H. Llamamos vivas a esas clases. En todas ellas cada origen se mantiene por encima o a la altura de sí mismo. Si alguna de las pendientes es inferior a uno, todos los términos suficientemente grandes de la clase bajan. Eso sale de la fórmula afín de cada prefijo. Para cada H fijo el recuento da también la densidad natural condicional entre los orígenes que aún no bajaron, pues las posibles excepciones son finitas.

En una clase n=N+9·2ᴴu, con el menor representante positivo N, F pide m=b+Bu positivo y menor que n para todo u≥0, y un reloj J tal que Tᴶ(m)=Tᴴ(n). Se permite J distinto de H. Al buscar también fórmulas que empiezan más adelante, **ninguna primera visita requiere esperar** en los cortes 16 a 25 de las clases vivas. Se usa la caracterización por inversas de [la rama impar](RAMA_IMPAR.md#qué-obliga-una-sola-familia-afín). En particular el plazo del visitante está limitado por su pendiente. Ausencia de F deja abierta la posibilidad de otro encuentro.

| H | Vivas | Con F hasta H | F nueva en H | Grupos mixtos |
|---:|---:|---:|---:|---:|
| 16 | 6800 | 0 | 0 | 0 |
| 17 | 13600 | 1135 | 1135 | 5 |
| 18 | 24575 | 1605 | 390 | 9 |
| 19 | 49150 | 6865 | 3655 | 22 |
| 20 | 90585 | 11265 | 2240 | 47 |
| 21 | 156935 | 16230 | 2065 | 91 |
| 22 | 313870 | 53020 | 20560 | 180 |
| 23 | 572830 | 82971 | 7701 | 352 |
| 24 | 983570 | 119262 | 6591 | 653 |
| 25 | 1967140 | 357070 | 118546 | 1254 |

Cada fila se calcula de nuevo sobre quienes siguen arriba. Las clases ya enlazadas que luego bajan desaparecen de esa población. Si siguen arriba, el encuentro se conserva al avanzar los dos relojes y restringir el índice. El cruce guarda en cada H las clases vivas enlazadas hasta H−1 y hasta H.

## Qué se pierde al guardar sólo el peso y la palabra

La familia del padre 91 con n=589915+1179648u y la del padre 159 con n=589983+1179648u tienen peso 11 en 16 y toman una mitad. En 17 se obtiene respectivamente

    797287 + 1594323u,       797378 + 1594323u.

En la primera clase la única inversa admisible por peso y pendiente es el propio origen. En la segunda se suma el menor m=531585+1062882u, que en un paso llega al segundo sitio. Las dos progresiones siguen arriba en todos los prefijos hasta 17. Los coeficientes de las dos salidas son iguales, sus términos iniciales deciden visitas diferentes.

Al agrupar por w_H y la palabra de paridad desde 16, en H=25 hay 2426 grupos no vacíos. En 1254 aparecen juntas clases con y sin F. **El peso final sí basta para contar cuántas continuaciones conservan la altura**, porque a partir de ahí la pendiente cambia por 1/2 o por 3/2. Esa separación permite [prolongar la garantía](RECUPERA_FRACCION.md).

## Control y conservación de la información

En [las máscaras por padre](fraccion_en_pie_20261215.jsonl) cada fila contiene r, peso inicial y diez pares de máscaras hexadecimales para H=16,…,25. El bit s indica la primera F en esa palabra, desde el comienzo o sólo en una cola, respectivamente. La primera entrada de la palabra es el bit más significativo de s escrito con H−16 cifras, con 0 para par y 1 para impar. Las [filas por grupo](peso_en_pie_20261215.jsonl) guardan H, s, peso final, vivas y enlazadas.

El [primer recorrido](control_fraccion_en_pie.py) prolonga el sitio y el origen simultáneamente y deja de buscar en la primera F. El [segundo](verificar_fraccion_en_pie.py) vuelve a los enteros N de cada corte, calcula el prefijo completo y retrocede por el último impar con sus pares finales, incluso si ya había una visita. El [cruce](control_peso_en_pie.py) vuelve a ampliar las máscaras y contrasta las primeras fechas por padre con el ensayo anterior. Véanse [primeras visitas](evidencia_fraccion_en_pie.txt), [segundo control](evidencia_verificar_fraccion_en_pie.txt) y [pesos](evidencia_peso_en_pie.txt).

Para reproducir en una carpeta de salida, copiar allí [los primeros enlaces](enlace_previo_20261215.jsonl) y usar [la lista de Lean](RAMA_IMPAR.md#reproducción).

    python3 -B control_fraccion_en_pie.py --salida "$directorio" --tope 25
    python3 -B verificar_fraccion_en_pie.py --ruta "$directorio" --pendientes pendientes.txt --tope 25
    python3 -B control_peso_en_pie.py --ruta "$directorio"
