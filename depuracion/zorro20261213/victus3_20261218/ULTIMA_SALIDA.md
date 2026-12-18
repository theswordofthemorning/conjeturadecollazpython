# Ratón y Vicuñas · Control de la última salida

18 de diciembre de 2026 · [Estimación a comprobar](VENTANA.md#3-cuánto-cuesta-no-ver-una-visita-larga) · [Lean](lean/UltimaSalida.lean) · [Python](control/ventana.py) · [Tabla](evidencia/ventana.txt)

## Qué verifica Lean

T actúa por mitad en pares y (3n+1)/2 en impares, desde un entero positivo y sin detenerse al pasar por 1. Un origen n sobrevive en el centro a t con corte K≥t si ningún m con 0<m<n tiene Tᵈm=Tᵗn y d≤K. El ensayo de los tres sitios también exige esa supervivencia.

* `barrera` verifica Tⁱn≥n hasta t. `inyectivo` prueba que dos supervivientes con el mismo centro coinciden.
* `alternativa` parte de un sitio y que tiene visitante sin que lo haya en d≤K. Si N≤n, se puede escoger un m de mínimo reloj d>K que se mantiene por encima del piso N en las fechas 1,…,d. O bien y sigue sobre ese piso L pasos más, o la primera salida de m bajo el piso después de arrancar tiene fecha d+a, con 1≤a≤L. Se incluye la igualdad al piso en la parte alta.
* `etiqueta` prueba que, fijados el sitio de la terna y los parámetros N,t,K, el triple formado por m, a y el resto del centro módulo tres identifica a lo sumo un origen en el segundo caso. La primera fecha de salida es única, luego m y a determinan d. El valor de y y el resto determinan el centro. Para los lados de los padres hay dos restos posibles. En el centro ni siquiera hace falta el resto.

[Axiomas](evidencia/axiomas_salida.txt) con Lean 4.32.2. No se formalizan la estimación analítica de la masa de las palabras altas, la periodicidad de los ensayos afines ni el paso al límite.

## Experimento independiente

Se mide en [2ᵏ,2ᵏ⁺¹), con K=k. El ensayo 1 incluye todos los orígenes y el 3 sólo la unión de los 6800 padres. A fecha t del origen se busca el menor reloj d de un visitante de cada sitio. En la terna se toma el mínimo entre el del centro y el máximo de los dos laterales. Se cuentan una vez los orígenes, no los encuentros.

Para los relojes libres el programa recorre los enteros en orden. Antes de insertar n se tiene para cada valor visitado por un menor el reloj mínimo y un testigo. Al insertar n se detiene su trayectoria al caer por debajo de n. La parte que sigue ya fue recorrida desde un entero menor, con menos pasos. En 1 se registran 1 y 2. El límite de 1024 pasos para la caída aborta el ensayo si no basta y no se aplica al concepto de visita libre. Para los datos publicados bastó en todos los enteros. Por inducción, la parada temprana es exacta para toda la ventana. En cada visita tardía escogida se verifican por cálculo directo la igualdad, el piso hasta d y, si hay salida en los L=k−t pasos siguientes, la unicidad de la etiqueta.

Un segundo cálculo invierte desde cada sitio con techo de reloj k y coteja el mínimo recortado en **todos** los orígenes. Para d tardío ≤32 también repite la búsqueda hasta d. La poda usa que Tʲm+1≤(3/2)ʲ(m+1). Al contrastar sin techo se usa el registro ascendente, sin prolongar el árbol inverso hasta cada d tardío.

Para el ensayo afín se recorren las clases del módulo de [Ventana, §4](VENTANA.md#4-ensayo-por-residuos-y-coste-de-una-cifra). A cada representante se le suma el módulo por 100·3ᵏ. Esto fija las comparaciones por pendiente y desempate. En efecto el término constante de una palabra de i pasos es a lo sumo (3/2)ⁱ−1. Al comparar Tᵈn′ con un sitio definido desde Tᵗn, la diferencia de pendientes sobre n′=n se vuelve entera al multiplicar por 3·2ᵏ. Las constantes ya escaladas tienen módulo menor que 100·3ᵏ. La integridad de las inversas relevantes se conserva en la progresión. Así se determina tanto la densidad periódica como el conteo en el intervalo concreto.

| k | t | Ensayo | Población | Vivos a K | Reloj libre | Siguen altos | Salen | Máximo d tardío |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 8 | 1 | 4096 | 143 | 126 | 14 | 3 | 36 |
| 16 | 16 | 1 | 65536 | 1363 | 658 | 705 | 0 | 65 |
| 18 | 16 | 3 | 3012 | 3012 | 2620 | 373 | 19 | 95 |
| 20 | 16 | 3 | 12091 | 12091 | 10489 | 1358 | 244 | 163 |
| 20 | 19 | 3 | 12091 | 9389 | 8153 | 1193 | 43 | 166 |

En las 16 filas del [archivo completo](evidencia/ventana.txt) el ensayo afín y el físico recortado dieron la misma clasificación en la octava. El conteo de los vivos de reloj libre puede ser muy distinto del recortado. La densidad afín es relativa a la población, en el período íntegro. La última columna de la tabla de arriba toma el mayor reloj mínimo entre los casos que deja pasar el corte. Las observaciones son finitas. No fijan una constante universal para el error.

Reproducir con `bash comprobar.sh ventana` en esta carpeta.
