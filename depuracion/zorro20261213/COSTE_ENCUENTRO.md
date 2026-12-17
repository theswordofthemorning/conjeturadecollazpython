# Ratón, Leonas, Cigarras y Vicuñas · Cuántas flechas nuevas hacen falta

16 de diciembre de 2026 · C107, B98 y A97 · [Prefijos](ENCUENTRO_MARCAS.md) · [Lean](CosteEncuentro.lean) · [Medición](CONTROL_TRANSICION.md) · [Evidencia](evidencia_transicion.txt)

## Pagar sólo las flechas nuevas

En T sobre los positivos con par a x/2 e impar a (3x+1)/2, también después de 1, fijar un selector e de hojas. Considerar dos redes de huellas con ambos límites anidados (L,H)≤(M,J). Cada fuente s tiene a lo sumo una [flecha](ComponenteTerminal.lean). En el grafo de terminales del corte mayor fijar un precio natural c(s) por usar esa flecha en cualquiera de los dos sentidos. Para las mediciones es cero si ya estaba activa y uno si aparece en la ampliación. Unidades de coste, pasos de T y fechas de red se cuentan por separado.

Dados dos lados admitidos en el corte mayor, se toma la distancia entre sus hojas seleccionadas. Para cada entero k≥0 se equivalen

- un camino de coste a lo sumo k entre esas hojas, permitiendo flechas en sentido contrario,
- dos prefijos dirigidos de coste total a lo sumo k, uno por hoja, que alcanzan el mismo terminal.

En especial, la existencia de algún k equivale a la conexión de los lados. La caracterización sirve con ciclos, con ceros y sin imponer un destino final. [CosteEncuentro](CosteEncuentro.lean) formaliza las dos implicaciones.

## Por qué se puede orientar

Por inducción, reducir la cola del camino a un encuentro. Si el primer paso era una flecha directa, anteponerla al primer brazo. Si era la inversa de t→s, la cola comienza en t. Cuando el brazo desde t es vacío, prolongar el otro por t→s. Cuando no lo es, por unicidad empieza por t→s y se puede recortar. En ambos casos el coste no crece. Para volver, unir un brazo con el inverso del otro.

Con precio cero en las flechas antiguas, todos los representantes de una componente inicial dan la misma distancia al resto. Se pueden contraer esas componentes, incluyendo como vértices sueltos los terminales nuevos. Cada camino se proyecta sin coste extra, y cada camino del cociente se levanta conectando los extremos dentro de las componentes a coste cero. En particular hay distancia uno entre dos componentes antiguas distintas exactamente cuando alguna flecha nueva pasa directamente de una a otra en cualquier sentido.

## Casos en que un bloqueo persiste

Si s sigue sin flecha, todo encuentro desde s se produce en s. El otro brazo tiene que llegar hasta allí y puede venir de un elegido menor. En cambio, si s≠1 tampoco hay camino a 1, porque 1 carece siempre de flecha. [sinSalida y bloqueado](CosteEncuentro.lean) certifican ambas afirmaciones. Para la inducción basta lo primero, con un origen estrictamente menor.

Cuando las redes finitas son acíclicas, cada componente inicial tiene un sumidero. El cociente conserva esa orientación funcional. El sumidero s≠1 tiene una única primera flecha posible determinada por su fuente n. Su destino tras contraer lo antiguo es a. Si a≠1 se define del mismo modo b desde a. Esto requiere a lo sumo dos pasos fuera del grafo activo. Las clases a=1, a≠1 con b=1 y b≠1 distinguen distancias futuras de una, dos o al menos tres activaciones dirigidas hasta la base. El tercer caso permite que jamás se alcance. Para que cada paso ausente se cuente, se usa que desde cualquier terminal distinto de uno hay una única fuente potencial y que 1 se mantiene fijo por convenio. El coste dirigido a la base no equivale al coste del descenso a un elegido menor.

El [control](CONTROL_TRANSICION.md) comprueba la aciclicidad sólo donde usa sumideros. La reducción formal a dos prefijos sigue válida sin esta comprobación.
