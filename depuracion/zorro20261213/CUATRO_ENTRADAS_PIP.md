# Ratón y Leonas · Cuatro entradas después de la salida PI

15 de diciembre de 2026 · [Primera entrada](TERCERA_ENTRADA_PIP.md) · [Por padre](tercera_pip_20261215.jsonl) · [Cruce de veinte grupos](cruce_tercera_pip_20261215.jsonl) · [Los nuevos calendarios](CUATRO_CALENDARIOS.md)

**Quedan clasificadas las primeras F en los cuatro pasos que siguen a PI, para cualquier longitud de la racha previa en las 1544 progresiones de un solo lado.** Si hay nueve impares o más en esa racha, las cuatro entradas siguen sin F. En los casos de longitud menor aparecen cinco progresiones donde el visitante tiene que usar el reloj máximo.

Se usan [T y la misma clase de orígenes](TERCERA_ENTRADA_PIP.md#fijar-el-sitio-que-falta). El corte 20 sigue a PIPI desde el corte 16. Se leen a≥1 impares y luego PI. En 22+a todavía falta la visita. En la tabla la palabra empieza justo después de PI. La fecha de la primera F es 22+a más la longitud de la palabra. P e I indican la paridad de la entrada. Cada palabra cubre la progresión completa que la realiza.

| a | Palabra que da F por primera vez | Reloj mínimo del menor |
|---:|---|---|
| 1 | P, IPP, IIPP | 0 |
| 1 | IPI e IIPI en los padres 127087 y 523375 | 29 y 30 |
| 1 | IPIP en los otros 1542 | 0 |
| 2 | PP, PIP, IPP, IIPP | 0, 0, 0, 1 |
| 3 | PP, IPP, PIPP | 0, 1, 0 |
| 3 | PIPI sólo en 127087 | 32 |
| 4 | PP, PIPP | 1, 1 |
| 5 y 6 | PPPP | 0 |
| 7 | PPPP | 1 |
| 8 | PPPP | 2 |

Para a=1 las palabras IPI de dos padres ya cubren sus continuaciones IPIP. Sólo se cuentan las primeras visitas. Los cinco casos de reloj 29, 30 o 32 cumplen 9m=8n+7. En cada uno, las únicas inversas admisibles son el menor indicado y la identidad en el centro.

## Excluir toda la cola

Sea S la palabra desde Y=T^(20+a)(n), incluyendo PI y de una a cuatro entradas más. Sean l su longitud y v su peso. El objetivo final tiene exponente 15+a+v. Con a≥9 el reloj cero es demasiado caro incluso en el caso de menor peso y mayor longitud. Si la visita entra por el mismo predecesor que el origen, ya existía en el paso anterior. Basta mirar la entrada contraria.

Para calcular su resto, aplicar a −1 las operaciones racionales de S sin decidir paridades. Si el valor obtenido es g y S acaba en I, el predecesor alternativo es de tipo par y se usa G=2g, δ=0. Si acaba en P, se necesita la entrada impar, G=(2g−1)/3 y δ=1. En este último caso el numerador de 2g−1 debe ser múltiplo de tres. De otro modo se excluye la alternativa.

Puesto que Y+1 es múltiplo de 3^(a+1), la diferencia entre el valor real y el calculado desde −1 adquiere v factores de tres, con denominador potencia de dos. La entrada alternativa y satisface entonces

    k=a+1+v−δ,    y≡G módulo 3ᵏ,    p=14+k,    H=19+l+a.

Una visita al sitio y debe respetar el exponente p y el presupuesto 9·2ᴴ. El algoritmo de [descarta](verificar_tercera_pip.py) retrocede j pasos manteniendo el exponente libre, inicialmente p. Cada impar consume una cifra ternaria y una unidad de exponente. Se corta si j más el exponente libre excede H+3. Si se agotan las cifras o el coste ya permite una visita, la prueba por restos queda inconclusa.

**Un descarte para a se conserva al aumentarlo.** El resto ya conocido de G no cambia. El exponente libre y H crecen en la misma cantidad, así que el corte por suma no se mueve. En cada nodo que antes costaba demasiado, aumentar a en uno triplica el coste y duplica el presupuesto. Por eso el mismo árbol finito sirve para todas las longitudes mayores.

De las treinta palabras posteriores a PI, veintisiete se descartan por esta vía para a≥9. Sólo hace falta comprobar IPP e IIPP para a de 9 a 12 y PPPP para a de 9 a 18. Son 18·1544=27792 objetivos. En esos casos se invierten en el representante físico el objetivo alternativo y la pendiente, descartando también entradas que sólo podrían ser menores al desplazar el índice. Se obtiene ausencia en todos los casos.

## Ganancia y controles

Cada unidad es 1/(6800·2²¹) de la población inicial pendiente. La [cobertura anterior](PREFIJOS_PIP.md#qué-se-cuenta-una-sola-vez) ya descontaba la partida binaria, los niveles y las otras reglas. Aquí sólo puede haber solape con desplazamientos de radio 128. La primera entrada añade 6890544 unidades. Las cuatro juntas añaden 18320885, de las que 2039660 corresponden a clases que siguen arriba. La unión es 88259087653207/233646220902400, un 37,77467 %.

En cada fila se guarda el padre y una lista de longitud a, palabra, origen, menor, reloj del menor, sitio común, unidades y solape. En el cruce agregado el índice sigue el orden de [la evidencia](evidencia_tercera_pip.txt). El total por fila toma esa palabra en los 1544 padres. La fórmula cuenta su primera F, la copa las clases ya cubiertas por desplazamientos y la intersección los casos comunes. Los totales de distintas filas pueden superponerse. Sólo se suman las diferencias de primeras visitas.

    python3 -B control_tercera_pip.py --ruta .
    python3 -B verificar_tercera_pip.py --ruta .

El [primero](control_tercera_pip.py) abre las dos entradas desde cada sitio hasta la primera visita o el cuarto paso para 1≤a≤8. El [segundo](verificar_tercera_pip.py) construye los índices desde el corte 16 e invierte sólo la entrada alternativa. Para los desplazamientos usan dos tablas de iterados o el recorrido paso a paso, respectivamente. El [contraste](evidencia_verificar_tercera_pip.txt) incluye la prueba por restos para la cola. Se trata de una reducción escrita con cuentas enteras y racionales. Lean certifica [el primer paso](TERCERA_ENTRADA_PIP.md) y los [calendarios de las excepciones](CUATRO_CALENDARIOS.md).
