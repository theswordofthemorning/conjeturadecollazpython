# Ratón, Leonas, Cigarras y Vicuñas · Fuga uniforme y cierre de una componente

16 de diciembre de 2026 · C117, B108 y A107 · [Trazas](ALTERNATIVA_TERMINAL.md) · [Lean para las diferencias](RangoRelativo.lean) · [Lean para el cierre](CierreComponente.lean) · [Evidencia](evidencia_sincronia.txt)

## Un solo límite para todas las elecciones

Sea T positivo, prolongado después de 1. Si x no repite valores, para **cada** cota N existe un instante M que sirve para **todas** las trazas desde x. Sus términos de índice ≥M superan N. Asimismo existe un plazo a partir del cual todas las rutas de bajadas desde Tⁱ(x), aunque se detengan antes de un terminal, terminan por encima de N.

En efecto, si Tⁱ(x)=Tʲ(y) y Tᵘ(x)=Tᵛ(y), se tiene Tⁱ⁺ᵛ(x)=Tᵘ⁺ʲ(x). Sin repetición se obtiene i+v=u+j y, por aditividad de las [cuentas de pares](PARES_RELATIVOS.md),

    P(x,i)−P(y,j) = P(x,u)−P(y,v).

Para cada y≤N que tenga encuentro basta fijar uno. Su diferencia limita todas las ventajas de x sobre y. Tomando una cota común se limita el índice de aparición de cualquiera de esos y en cualquier traza, pues cada salto consume una unidad como mínimo. Las bajadas desde Tⁱ(x) dan ventaja al menos P(x,i). Esta cuenta crece sin cota ya que toda racha de impares es finita. Los límites se obtienen por existencia. Hallar todos los y con encuentro sigue pendiente.

## Componente cerrada

En Red(L,H) se admiten los lados 9k+2 y 81k+20 con 0≤k<L y fechas desde 0 hasta H, ambas inclusive. Fijar L y un lado admitido x. Llamamos cerrada a su componente si contiene todas las hojas de Tⁱ(x) para todo i≥0. Esta propiedad se transmite a todos sus lados por [igualdad de las uniones](PROLONGACION_TOTAL.md).

**Existe H con la componente de x cerrada si y sólo si T desde x repite algún valor.** Si hay repetición en a<b basta H=b, pues todo valor posterior aparece antes. Recíprocamente, los extremos de todas las incidencias en Red(L,H) están acotados por el máximo de los prefijos de sus 2L lados. La fuga uniforme impide el cierre. Basta incluso que reaparezcan hojas de valor acotado a fechas arbitrariamente tardías para deducir repetición. Esta prueba distingue un cierre para todos los plazos de una pausa en el crecimiento.

## Un encuentro prescrito

Si x no repite, para **cada** H existe un n tal que cada lado de su componente visita 27n+20 en una fecha propia mayor que H. Además se pueden exigir H y n simultáneamente mayores que cualquier cota dada. Para ello se usa la fuga en x y se toma H suficientemente grande. El valor común procede de la [fórmula de las tres fechas](SINCRONIA_HUELLAS.md).

[Monks, Monks, Monks y Monks, teorema 6.4](https://arxiv.org/pdf/1204.3904#page=22) garantizan una visita a 20 módulo 27 para trayectorias divergentes y ciclos no triviales. Aquí se identifica un valor concreto por la salida de la componente y se obtiene la fecha relativa para cada lado. Esta conclusión usa la existencia de salida. El argumento de fuga no cubre un ciclo no trivial. La [nota sobre 26](VISITA_VEINTISIETE.md) detalla la lectura del artículo y el control local. No se reivindica prioridad.
