# Ataque múltiple propuesto por Omar

23 de diciembre de 2026 · [Inicio](README.md) · [Igualdad identitaria](CodexBDeLoInfinitoALoFinito.md).

**Aplazado por Omar.** Se mantiene el ataque de [Avocetas](CodexBAvocetas.md).
Este documento deja el diseño para retomarlo. No se ha creado una tabla
ni se ha modificado `afirmaciones.db` con este plan.

## Una pregunta común

¿Se repite la **razón** que permite retirar una excepción? Para una columna
del amarre, tomar \(D=2^d,\ 1\le i<D\), comparar \(2D+i\) y \(3D+i\)
con relojes independientes. Para un padre, tomar \(P_r(t)=r+589824t\)
con \(t\) natural y buscar un positivo menor que llegue a la misma órbita.
En ambos ensayos, \(T\) divide los pares por dos y aplica \((3x+1)/2\)
en los impares, incluso en 1. Los relojes empiezan en cero.
El [paso de 6815 a 6800 padres](../../depuracion/zorro20261213/QUINCE_MENOS.md)
es un precedente de cómo se certifica una familia completa.

Conservar el viajero concreto, o la progresión con su variable libre.
Un mismo resto en dos niveles puede representar conjuntos distintos.
Cuando el caso sea una firma, guardar sus copias y distinguir los
resultados para alguna copia de los resultados para todas. No cruzar
una cuota de casillas con una propiedad de un entero como si fueran lo mismo.

## Qué observar en cada línea del inventario de Omar

| N.º | Método | Dato que permitiría contrastarlo con otro |
|---:|---|---|
| 1 | Paridades y fórmula afín | Palabra, peso, término independiente y módulo |
| 2 | Reunión con un menor | Socio, dos fechas y valor común |
| 3 | Reformulaciones | Pareja o tablero y sentido de la implicación demostrada |
| 4 | Imitación de ciclos negativos | Ciclo, fase, longitud y primera salida |
| 5 | Exclusión de una fuga | Hipótesis del techo, visita y repetición exacta |
| 6 | Ciclos positivos | Longitud, peso y desigualdad que excluye al candidato |
| 7 | Densidad | Población, medida, numerador y denominador |
| 8 | Excursiones | Ley, condicionamiento y umbral de la cola |
| 9 | Contracción y matrices | Transformación exacta y dominio de la desigualdad |
| 10 | Reescritura y SAT | Reglas habilitadas y certificado comprobable |
| 11 | Otros mapas | Mapa de control y propiedad que distingue ambos mapas |
| 12 | Redes de encuentros | Enlaces en orden y condición de paso entre padres |
| 13 | Plazos y cobertura | Dos límites, huecos y reloj que quedó libre |
| 14 | Finitud | Estado, transición y propiedad que sobrevive al recorte |
| 15 | Trabajos ajenos | Referencia, teorema concreto e hipótesis comprobadas |

Primero separar los casos retirados por cada método y los que sólo
retira una combinación. Buscar después dos casos con los mismos datos
y distintas continuaciones. Una pareja así refuta ese resumen de datos.
Una coincidencia en el barrido sugiere una regla. Para probarla hay que
justificar su conservación en cada paso y el cierre de todas las salidas.
La [barrera de los plazos](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)
y las [dos continuaciones de R65](CodexBSinTabla17.md) sirven de controles.

## Caso para el primer contraste

En la conversación se observó un regreso por los padres 31483 y 393319
a fechas 52 y 6. Se puede verificar un encuentro ya a fechas 51 y 5.
Esta cuenta escrita da un caso de control para los métodos 1, 2, 9 y 13.
No se atribuye al censo una mejora de cobertura.

Para \(t\ge0\) tomar
\[
 X=224707342007035+2^{51}t,\qquad
 Y=219156244136839+32\cdot3^{29}t.
\]
La iteración en los dos términos constantes da
\(T^{51}X(0)=T^5Y(0)=554739242971376\), con pesos 33 y 4.
La elevación por paridades da el mismo incremento \(3^{33}t\)
a las dos salidas. Tanto la constante como la pendiente de \(Y\) son
menores que las de \(X\), pues \(3^{29}<2^{46}\). La pendiente de la
rama original por sí sola da \(3^{33}>2^{51}\). Tenemos así una
reunión con un menor en un corte expansivo. Para conservar el padre
31483 se toma \(t\equiv0\pmod9\). En el ejemplo original \(t=1120770\).
**Alcance.** Es una subfamilia. No se afirma que la fecha sea mínima
entre todos los socios ni se da por terminado el padre.

## Almacenamiento propuesto

En `afirmaciones.db`, crear al reanudar una tabla `ataque_combinado`
con una fila por caso, método, prueba y versión. Indexar esa clave y
el par método y veredicto. Guardar lote, mapa, dominio, parámetros,
ley si corresponde, resultado, tipo de evidencia, ruta y referencia
al registro estable. Para enteros que no caben en 64 bits usar cadenas
decimales. Un caso sin ensayo carece de fila. Distinguir un límite
agotado de una imposibilidad demostrada. Evitar duplicados al repetir
la carga y conservar versiones anteriores.

El registro versionado y [el generador](../../guardarafirmaciones.py)
deben reconstruir las filas. Comprobar una copia temporal, las referencias,
la lectura por caso y la conservación de las tablas previas. La copia
local revisada tenía 2893 afirmaciones. El catálogo del 20 de diciembre
contiene 3342. Enlazar por clave comprobada. Mantener fuera de este
circuito la captura literal de conversaciones.
