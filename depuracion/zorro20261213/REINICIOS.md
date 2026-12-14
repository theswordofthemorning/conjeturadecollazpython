# Gatas y Leonas · Volver al mismo tipo de par con otra pendiente

[Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Recorrido](RECORRIDO.md) · [Lean](Reinicios.lean) · [Conteo](control_reinicios.py) · [Salida](evidencia_reinicios.txt)

**Dos reglas dan pares consecutivos de nuevo, una a los 2 pasos con pendiente 3/4 y otra a los 51 con pendiente 3³⁵/2⁵¹>22.** Se pueden intercalar libremente y después juntar el par. El reloj de la primera reunión puede fijarse de antemano mientras la pendiente varía exponencialmente. Es una prueba de que el reloj por sí solo pierde información sobre el crecimiento.

## Qué fallo abrió esta búsqueda

T es el atajo positivo, con la división incluida en el paso impar. Se continúa después de 1. Para (r,r+1) buscamos la primera fusión a igual reloj h y peso s, número de entradas impares de cada lado. Medimos los restos r módulo 2ʰ con el mismo peso. Un 00 aquí son **dos entradas pares a la misma fecha**, una en cada recorrido. Esto es distinto de dos mitades consecutivas en una órbita de [Perdices](../perdices20261007/SALIDAS.md).

Si hay 2m pasos mixtos, cada lado hace m impares en ellos por el balance de [Jirafas](../../teoremadejirafas.txt). Con d pasos 00, la cuenta es s=h−m−d. En el primer control hasta h=16 parecía que el máximo para cada m posible era h−m−1, siempre con una sola clase que lo alcanzaba. Conservamos el veredicto antes de modificar las reglas.

Una explicación de las clases vistas nace al reunir [Yeguas](../../nuevasfusion.py), [Conejas](../../conejas.lean), [Gatas](../../teoremadegatas.txt) y [Panteras](../../recursionvertical.lean). Para j≥1 tomar el par (2ʲu−2,2ʲu−1) positivo con u impar y 3^(j−1)u≡3 mod 4. El primer miembro divide primero, los dos suben juntos j−1 veces y comparten una mitad. En el siguiente paso se juntan. El tiempo es j+2, el peso j y hay dos mixtos. Anteponer m−1 reinicios cortos de Gatas añade 2m−2 mixtos y m−1 impares por lado. Resulta una clase con d=1 para cada 1≤m≤⌊(h−1)/2⌋, mediante j=h−2m. Son distintas por m.

La cadena completa separa tres umbrales que el primer control no veía.

| Pregunta | Primera fecha | Qué cambia |
|---|---:|---|
| ¿Aparece otra clase con exactamente un 00? | 27 | 14 clases frente a las 13 de la construcción. |
| ¿Hay otro primer retorno a par consecutivo equilibrado sin 00? | 51 | Se invierte el orden y la pendiente supera 22. |
| ¿Puede darse la primera fusión equilibrada sin ningún 00? | 58 | Una clase da s=39, m=19 y d=0. Supera la pendiente anterior por un factor tres a esos mismos h y m. |

Las fechas mínimas proceden de conteo finito. Las dos familias completas de 51 y 58 tienen además certificados positivos en Lean. La conjetura exploratoria del máximo único no era un enunciado previo del zoológico.

## Tres clases que se pueden encadenar

Cada fila vale para cualquier u≥0. El origen es (r₀+2ʰu,r₀+2ʰu+1). La salida indicada es para u=0. A cada valor final se le suma 3ˢu.

| Regla | h | s | r₀ | Salida en orden inicial |
|---|---:|---:|---:|---|
| Gatas | 2 | 1 | 1 | (1,2) |
| Retorno largo | 51 | 35 | 1513982993104891 | (33638384699339849,33638384699339848) |
| Fusión | 58 | 39 | 264810192172307783 | (3723264435858656327,3723264435858656327) |

En cada fila las paridades son fijas. No hay 00 ni igualdad antes del final. La segunda fila vuelve por primera vez a distancia uno con pesos iguales en 51. La tercera no tiene ese retorno previo. El [control](control_reinicios.py) coteja las posiciones y los pesos en los representantes. En un prefijo de peso igual, la distancia al trasladar la clase permanece constante, así que la prueba del primer retorno sirve para todos los integrantes. Lean 4.32.2 verifica en `Reinicios.retorno` y `Reinicios.fusion` los dos últimos renglones, las cuentas de impares y la condición `libre`. El lema `sigue` convierte esta condición en ausencia de 00 y desigualdad hasta el último paso, excluido. Las cinco inspecciones de axiomas sólo usan propext y Quot.sound.

**Prueba escrita de la composición.** Después de un retorno, ordenar los dos sitios deja un mínimo A+3ˢu. Para imponer la próxima fila de longitud l, basta resolver A+3ˢu≡r₀ mod 2ˡ. Hay un único resto por imparidad del coeficiente. Al escribir u=u₀+2ˡv, el coeficiente del nuevo mínimo es 3 elevado al peso acumulado. Se puede repetir. La inversión del orden sólo intercambia etiquetas. Las clases obtenidas de decisiones distintas son disjuntas porque en la primera discrepancia los dos retornos tienen tiempos de primer regreso diferentes.

Con p reinicios cortos, q largos y la fusión final hay por tanto al menos binomial(p+q,p) clases distintas sin 00, todas con

    h = 58 + 2p + 51q,     s = 39 + p + 35q.

Por ejemplo, dos largos y 51 cortos ocupan por separado 102 pasos. Formar b bloques de 102, cada uno de uno de esos tipos. Si l son del tipo largo, la primera fusión vale h=58+102b y el peso es 39+51b+19l. Entre extremos, a reloj fijo, la razón de pendientes es **3^(19b)**. Los exponentes expresan pendiente frente al valor inicial y no el cociente exacto entre dos sitios. La contracción final tampoco determina el primer descenso. En el representante de 51 el miembro inferior ya bajó en 40.

## Tablero de control a 262 pasos

Escoger uniformemente las cuatro clases de dos bloques seguidos por la fusión. Todas pesan 2^(−262) antes de condicionar. F mide la parte con pendiente final menor que uno, suficiente para el descenso de ambos orígenes bastante grandes de la clase. C mide la parte donde al segundo paso ya se puede reutilizar el problema del par consecutivo con pesos iguales, para todas las continuaciones. La condición de C se lee en el primer bloque. La de F se calcula sin consultar esa prueba de retorno.

| Bloques de 102 | Peso común | F | C |
|---|---:|---|---|
| corto, corto | 141 | sí | sí |
| corto, largo | 160 | sí | sí |
| largo, corto | 160 | sí | no |
| largo, largo | 179 | no | no |

Las comparaciones son 3¹⁶⁰<2²⁶²<3¹⁷⁹. Sale F=3/4, C=1/2, suma 5/4, intersección 1/2 y ganancia de cobertura cero. El orden cambia la prontitud del retorno aun dejando intactos el tiempo y el peso finales. Aquí se cuentan dos propiedades locales distintas. El retorno sólo reutiliza una fórmula y no asegura llegada a 1.

## Por qué el conteo excluye plazos anteriores

Usamos las [seis leyes de Leonas](../../cadenakc.lean). En el nivel k>0, v es el sitio con menos impares y el otro es 3ᵏv+c. En k=0 ordenamos por tamaño, dejando c>0. Una fusión equilibrada es la llegada a (0,0). Se absorbe allí. Cada bit de v se puede imponer en el siguiente nivel binario del origen, pues la pendiente en la cifra libre es una potencia impar de tres. Las dos opciones se cuentan con multiplicidad, sin tratarlas como probabilidades de una órbita individual.

- Si c es par la rama 00 lleva a (k,c/2). Para evitar 00 sólo se conserva (k,(3c+1−3ᵏ)/2).
- Si c es impar una rama sube a (k+1,(3c+1)/2). La otra baja a (k−1,(c−3^(k−1))/2) si k>0, tomando valor absoluto en la vuelta al piso cero. Desde k=0 esa otra rama entra en (1,(1−3c)/2).

La única entrada en absorción es desde (1,1). Para contar sin 00 se multiplican los números de caminos a cada estado en el corte por los números de caminos desde allí al destino. Hacia atrás se invierten las mismas ecuaciones enteras, admitiendo los dos signos al volver desde la frontera. Para fusiones se añade el último paso. Para un primer retorno diferente del corto, la primera rama a (1,2) queda fija por 11. La otra llega a (1,−1), desde donde sólo queda el retorno corto o (2,−1) en dos pasos. Se busca el primer camino desde ahí a (0,1). El primero tarda 49 pasos adicionales.

Se cotejaron cortes 36 sin poda y 34 con la exclusión de [Cabras](../../cabras.lean) para k>0 y 3 divisor de c. Hasta h=61 hay exactamente 1, 3 y 3 fusiones sin 00 en 58, 60 y 61, cero en las demás fechas. El conteo con un 00 lleva un contador adicional hasta h=27. Una implementación directa recorre por separado todos los residuos positivos hasta h=16. La ausencia de una fusión más temprana **en el resto de las clases** se basa en esos cálculos enteros y la reducción escrita.

```bash
python3 -B control_reinicios.py --directo 16 --cortes 36 34
lean Reinicios.lean
```

Usar la carpeta de módulos de [la primera comprobación](QUINTA_SALIDA.md#reproducción). El [control sin descenso interior](VIGENTES.md) cambia las primeras fechas a 52 y 63. La pendiente final grande de los ejemplos de 51 y 58 ocultaba un descenso previo.
