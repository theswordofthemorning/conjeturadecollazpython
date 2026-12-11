# Vicuñas y Cigarras. Revisión local del 10 de diciembre

Usamos el atajo positivo $T$, con una división por dos en cada paso y la operación $3n+1$ previa si la entrada es impar. Un encuentro equilibrado exige el mismo valor y el mismo número de salidas impares al mismo paso. Una visita antes del descenso permite cualquier reloj del visitante, pero exige que el candidato todavía no haya bajado de su semilla. Los presupuestos de la comparación son los del [acta del día 9](../revision20261209/SESION_Y_RUTAS.md).

## Cobertura e intersecciones al cierre del día

| Pregunta | Resultado y alcance | Evidencia |
|---|---|---|
| ¿Qué falta para Collatz? | Basta una visita de un menor para cada entero de los restos 3 y 7 módulo 12. La cobertura individual sigue abierta. | [Partición y criterio formalizado](COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos) |
| ¿Dónde se cruzan las familias? | Cualquier lista finita de progresiones aporta visitantes a un sitio común en una subprogresión de destinos. También existen reuniones en potencias de dos. | [Construcción](CRUCES_ENTRE_PROGRESIONES.md) · [Llegada al 1](CITAS_EN_POTENCIAS_DE_DOS.md) |
| ¿Cuánto cuesta el visitante? | Todo positivo coprimo con tres admite uno de 3 mod 24 de tamaño ≤64x+35. El descenso de las semillas suficientes continúa pendiente. | [Tabla](COBERTURA_TERNARIA_ADAPTATIVA.md) · [Óptimo](OPTIMO_DE_LA_PROGRESION.md) · [Semillas](SEMILLAS_DE_INTERSECCION.md) |
| ¿Cuándo se ve un menor? | Hay ventanas arbitrariamente largas sin menores en destinos convergentes. En las dos referencias se calcula el primer fallo posible al fijar la precisión ternaria. | [Ventanas](VENTANAS_SIN_MENORES.md) · [Reloj](RELOJ_DEL_PRIMER_TRIT_LIBRE.md) · [Densidad condicional](DENSIDAD_DEL_PRIMER_FALLO.md) |
| ¿Desde qué entero vale la garantía? | Para H≥2, D≥8 y H≥D−1 vale desde el primer positivo de la clase certificada. Su escala logarítmica se conoce cuando ambas precisiones crecen. | [Comparación física](UMBRAL_DE_LA_RAMPA.md) · [Altura](ALTURA_DE_LAS_CLASES.md) |

El [censo de la primera unión](PRIMERA_UNION_CON_MENORES.md) cubre cada origen entre 2 y 100000. El [mapa completo](../mapa20261011/MapaDependenciasComplex.html) enlaza las dependencias y el [estado breve](../../ESTADO_INVESTIGACION.md) conserva la pregunta pendiente.

## Qué aportan las dos clases del cuarto

Para $m=2^t u-1$, con $u$ positivo impar y exactamente una división tras la rampa, fijamos el sector por $3^{t-2}u$ módulo 8. A plazo $t+3+8$ contamos encuentros equilibrados antes del descenso en las 256 clases de cada sector.

| Rampa | Sector | Sólo los tres primeros | Los tres y el cuarto | Sólo el cuarto |
|---:|---:|---:|---:|---:|
| 8 | 3 | 3 | 0 | 0 |
| 8 | 7 | 3 | 0 | 0 |
| 12 | 3 | 19 | 0 | 2 |
| 12 | 7 | 9 | 0 | 0 |

Las dos visitas del cuarto en el sector 3 ocurren en el paso 22, con 14 impares. Sus representantes son 3 387 391 y 7 581 695 módulo $2^{23}$. De hecho forman una sola clase módulo $2^{22}$, el módulo del encuentro. En el primer representante el destino es 3 862 808 y el alumno 2 575 205 llega allí en un solo paso impar. Al aumentar $m$ en $2^{22}$, se conservan las palabras de paridad y el destino aumenta en $3^{14}$. El alumno aumenta en $2·3^{13}<2^{22}$, de modo que sigue siendo menor en toda la progresión. **Ganancia cero sobre el inventario a 32**, incluso antes de aplicar la criba sincronizada a 20. En general, en el primer encuentro de dos trayectorias con entradas distintas al sitio $y$, la entrada impar es $a=(2y-1)/3$. Si $2y<3m+1$, ese mismo encuentro ya tiene un certificado de un impar.

## Un encuentro que supera el inventario

Manteniendo $t=12$ y el sector 3, el cuarto vecino de **534 556 671** llega a **5 207 631 365** en el paso **30**. Ambos llevan 21 impares. El primer descenso ocurre en el paso 42, a 308 948 834. Cada uno de los tres primeros vecinos llega al ciclo de 1 sin visitar ninguno de los 42 sitios anteriores al descenso del candidato. El árbol inverso con el peso exacto en el paso 29 carece de alumnos menores. En el 30 tiene dos, $m-4$ y $m-6$. La persistencia del encuentro equilibrado excluye cualquier sincronía anterior con un menor.

La ganancia puede contarse para **una clase binaria prescrita**. Escribamos $r=534\,556\,671$. Para $m=r+2^{30}k$, $k≥0$, el destino común aumenta en $3^{21}k$. Estas son las palabras de paridad hasta el encuentro.

```text
m      111111111111010010000111111100
m−4    110110110110011001110111111101
```

A tiempo 29, trasladar la semilla en $2^{30}k$ traslada también en esa cantidad todas las preimágenes de igual peso. En efecto, la imagen se traslada en $2·3^s k$, donde $s$ es el peso a tiempo 29. Al invertir una palabra con $s$ impares se conservan todas las congruencias módulo $3^s$ y la preimagen se traslada en $2^{30}k$. Así toda la clase supera la criba sincronizada hasta 29, que incluye la de 20.

Al cruzar esta clase con el [inventario completo](../revision20261209/INVENTARIO_POR_CANDIDATO.md) sobreviven **41 936 clases módulo $2^{32}3^9=84\,537\,841\,287\,168$**. Las descarta el cuarto en el paso 30. La cuenta usa los siguientes filtros.

- La criba directa de hasta nueve impares deja 10 538 restos ternarios de los $3^9$ iniciales. Hasta el paso 6 del candidato sobreviven 10 484 de ellos al árbol inverso de siete impares. La palabra binaria inicial es común a las cuatro extensiones hasta 32.
- Desde el paso 7 ya han ocurrido al menos siete impares. Fijada la extensión binaria, cada sitio del candidato tiene entonces el mismo resto módulo $3^7$ para todas las clases ternarias iniciales. La comparación con las preimágenes de siete impares y con la semilla depende sólo de esa extensión, por el [certificado de bordes](../revision20261209/BORDES_ENCUENTROS.md). Las cuatro extensiones superan los pasos 7 a 32. El censo triangular del inventario cubre ese plazo, incluidos los candidatos donde las raíces son enteras.
- El teorema chino da $10\,484·4=41\,936$. Un cotejo independiente mediante las pendientes y aditivos de las palabras inversas sitúa los 54 descartes ternarios en el paso 1 y acepta las mismas cuatro extensiones. El recuento mide la contribución de esta progresión, sin pretensión de agotar las del cuarto vecino. La comprobación de visitas con reloj ilimitado de los tres primeros corresponde al representante indicado.

**Camino adicional.** Buscar cómo se produce el primer encuentro alto del cuarto al variar la longitud de la rampa. Para $t=3b$, al acabar la rampa el cuarto está en $X=9^b u-5$ y el candidato en $3^b X+5·3^b-1$, con $b$ impares de ventaja. Se deduce al iterar $T^3(8v-5)=9v-5$ y sustituir $T^t(m)=3^t u-1$. Es una entrada explícita al [cálculo por pares de Cigarras](../revision20261209/RELOJES_TRIANGULOS.md) con nivel variable. El paso siguiente es identificar condiciones sobre $u$ y $b$ que fuercen el encuentro antes del descenso y comprobar cuáles superan las preimágenes baratas. El sector restringe los bits iniciales de $X$. Un traslado en $k$ conserva una palabra a $t$ fijo y por sí solo deja abierta la variación en $b$.

## Una cifra para la nota de Zenodo

Para $t=512$ hay 296 pasos adicionales garantizados sobre la altura inicial después de $t+3$. Los plazos 8 y 15 caben enteros. La [prueba del cuarto](../revision20261209/RADIO_ANTES_DEL_DESCENSO.md) da como cota superior la fracción exacta $Q=3·2^{-2048}\sum_{j=1101}^{2048}\binom{2048}{j}$, aproximadamente 0,00107825527. Para cada signo, si una fracción $A$ ya ha reunido a los tres, $P(R=3)≥A-Q$, permitiendo cualquier correlación. Se toma densidad en $u$ a $t$ y sector fijos.

| Pasos adicionales | Encuentros + | Cota inferior de radio 3 (+) | Encuentros − | Cota inferior de radio 3 (−) |
|---:|---:|---:|---:|---:|
| 8 | 19/256 | 7,314 % | 9/256 | 3,407 % |
| 15 | 3829/32768 | 11,577 % | 3053/32768 | 9,209 % |

Las garantías están redondeadas hacia abajo y usan las colas binomiales marginales. La lectura independiente del paso a visitantes de reloj ilimitado y el cotejo de prioridad siguen pendientes antes del depósito. La evidencia previa de Lean cubre las identidades y las desigualdades enteras. La prueba de densidad es escrita. [Visitas tardías](../revision20261209/VISITAS_SIN_TOPE.md) · [Alcance y axiomas registrados](../revision20261209/evidencia_radio_descenso.txt).

## La reserva de Frinkle y Nikzad

Para una carga fija $q$, el número de piezas en $[Y,1{,}065Y)$ cuenta los comienzos de rachas. Se cuenta el borde izquierdo si tiene carga $q$ y, en el interior, cada semilla de carga $q$ cuyo vecino izquierdo tenga otra etiqueta, incluida la no terminación. La media por pieza es la ocupación dividida por ese conteo. Hay cotas condicionales para la ocupación y para el número de piezas incluso a carga fija. Falta controlar su cociente con precisión comparable a la de la media por bandas. Una estimación de esos comienzos condicionada a $q=-12$ atacaría directamente el denominador. [Cota de ocupación](../revision20261209/VENTANAS_CARGA.md) · [Piezas a carga fija](../revision20261209/PIEZAS_CADA_CARGA.md) · [Media y ejemplo 1035/499](../revision20261209/LONGITUDES_PIEZAS.md).

Los controles enteros de esta revisión se reproducen desde la raíz con `python3 -B depuracion/revision20261210/cotejar_rutas.py`. Reutilizan el [verificador del radio](../revision20261209/cotejar_radio_descenso.py) y el [cotejo por árbol inverso](../revision20261209/cotejar_tres_familias.py). [Script de la revisión](cotejar_rutas.py).
