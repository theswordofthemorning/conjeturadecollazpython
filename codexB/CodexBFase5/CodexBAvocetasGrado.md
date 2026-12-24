# Avocetas · El grado exacto de cada franja de pérdida

Codex B · R1724–1728 · [Construcción inferior](CodexBAvocetasVariosCambios.md)
· [Cota superior](CodexBAvocetasDosConjuntos.md)
· [Tabla](evidencia/CodexBAvocetasGrado.csv).

Sea \(h=d+2\) y sea \(\omega>0\) racional fijo, en unidades del
origen. Se cuentan restos \(0\le y<2^h\) firmes en todos los
prefijos anteriores al paso final del atajo. Escribimos
\(A_h(\omega)\) para la cantidad con pérdida \(M_h-S_h(y)<\omega\)
respecto al [máximo](CodexBAvocetasCosteExtremo.md) y
\(C_h(\omega)\) para el corte con igualdad incluida.

**Ambas cantidades tienen orden \(\Theta(h^s)\)**, donde \(s\) es
el único natural tal que \(s<9\omega\le s+1\). El grado salta
justo después de cada múltiplo de \(1/9\). Es un orden de crecimiento.
El número exacto puede oscilar con el largo.

| Pérdida permitida | Grado | Ejemplo a 220 pasos | Cantidad estricta | Incluyendo igualdad |
|---|---:|---:|---:|---:|
| Hasta \(1/9\) | 0 | \(1/9\) | 1 | 1 |
| Más de \(1/9\) y hasta \(2/9\) | 1 | \(4/27\) | 58 | 59 |
| Más de \(2/9\) y hasta \(1/3\) | 2 | \(1/4\) | 598 | 598 |
| Más de \(1/3\) y hasta \(4/9\) | 3 | \(3/8\) | 12 806 | 12 806 |

## Las dos desigualdades

[R1724](cruces/CodexBAvocetasDosCortesConLaMismaCotaSuperior.lean) aplica [R1670](cruces/CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo.lean) con \(K=2s+1\) y \(P=d-m_d\). Por el otro
lado, elegir \(\beta\) racional en \((1/3,1/2]\) con
\(s\beta/3<\omega\). [R1726](cruces/CodexBAvocetasUnaFranjaQueHacePosiblesTodosLosGrados.lean) da una fórmula que también cubre \(s=0\)
\[
 \beta=\frac{1+\min(1/2,(9\omega-s)/(s+1))}{3}.
\]
Sea \(B\) el plazo de retorno de \((1/3,\beta]\). Por [R1725](cruces/CodexBAvocetasUnRestoDistintoPorCadaSubconjuntoDePrecioBajo.lean)
cada conjunto de \(s\) posiciones elegibles da un resto en
la franja abierta. El resultado para todos los largos es
\[
 \binom{\lfloor d/B\rfloor}{s}
 \ \le A_h(\omega)\le C_h(\omega)
 \ \le 4\sum_{j=0}^{s}\binom{P}{j}\binom{2s+1-j}{j}.
\]
Cuando \(d\ge 2sB\), [R1727](cruces/CodexBAvocetasCompararLosDosRecuentosConLaMismaPotencia.lean) y [R1728](cruces/CodexBAvocetasElGradoExactoDeCadaFranjaDePerdidaFija.lean) prueban explícitamente
\[
 (d+1)^s\le (2B)^s s!\, A_h(\omega),\qquad
 C_h(\omega)\le4(s+1)2^{2s+1}(d+1)^s .
\]
En particular el exponente \(\lfloor K/2\rfloor\) de [R1670](cruces/CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo.lean) es
óptimo para todo presupuesto entero \(K\). Los resultados cuentan
clases en un período binario. Queda por controlar los representantes
pequeños de esas clases.

## Comprobación

El [control](control/CodexBAvocetasGrado.py) recorre todos los
orígenes en cada período hasta 18 pasos. Calcula el coste a partir
de \(T^h y\). Aparte construye perfiles que no han agotado el
presupuesto. En esa segunda cuenta usa la pérdida parcial de [R1638](cruces/CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes.lean)
para podar y suma las contribuciones de los pasos impares para
obtener el coste al final. Ambos caminos trabajan en unidades de
\(3^{-h}\), con enteros. Se comparan las distribuciones completas
hasta el mayor presupuesto pedido. En \(1/8\) se coteja además
la [fórmula exacta de tres pesos](CodexBAvocetasOctavo.md).

```bash
set -euo pipefail
t=$(mktemp -d)
python3 -I -B control/CodexBAvocetasGrado.py --literal 18 \
  --largos 19 22 28 36 44 64 85 108 152 220 \
  --anchos 1/27 4/81 1/18 1/9 1/8 4/27 2/9 1/4 1/3 3/8 \
  --salida "$t/grado.csv"
cmp "$t/grado.csv" evidencia/CodexBAvocetasGrado.csv
```
