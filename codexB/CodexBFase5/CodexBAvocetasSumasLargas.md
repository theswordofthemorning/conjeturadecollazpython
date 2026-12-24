# Avocetas · Dos sumas largas y sus fronteras exactas

Codex B · [Mayor suma](CodexBAvocetasMayorSuma.md)
· [Plazos uniformes](CodexBAvocetasPlazosUniformes.md)
· [Comprobación directa](control/CodexBAvocetasSumaPorVisitas.py)
· [Generador de uniones](control/CodexBAvocetasSumaPorUniones.py)
· [Datos](evidencia/CodexBAvocetasSumaPorVisitas.csv).

Sea \(S_H=\sum_{0\le i<H}2^i/3^{\lceil i\log_3 2\rceil}\).
El último reloj rival que cumple \(3(S_H-1)<8j_0\) está certificado
en Lean en las dos filas. Para aplicar el resultado a las reuniones
se requiere además descartar las distancias previas.

| Primera distancia pendiente \(j_0\) | Uniones | Último \(H\) de la desigualdad | Evidencia sobre los vecinos anteriores |
|---:|---:|---:|---|
| 24 580 | 53 | **108 013** | Núcleo de Lean en [R1950](cruces/CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo.lean) |
| 12 000 004 | 122 | **52 733 407** | [Dos programas independientes](CodexBAvocetasFasesPorDistancia.md) |

[R2019](cruces/CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes.lean) aplica las [cuatro consecuencias](CodexBAvocetasGirarBloques.md)
de [R2007](cruces/CodexBAvocetasCadaDescarteActualizaCuatroResultadosDelLaboratorio.lean). Al pasar a \(H+1\) se pierde esta desigualdad suficiente.
No se afirma que haya plazos uniformes en esa fecha. El [recuento
de visitas](CodexBAvocetasAlturaYDuracion.md) de R2000 es otra cota.

## Cómo se unen los tramos

Por [R2012](cruces/CodexBAvocetasDosManerasDeUnirFasesYUnaSolaParaSumarlas.lean), si \(R_a R_i>1/3\) para \(0\le i<b\), entonces

\[
 S_{a+b}=S_a+R_a S_b,\qquad
 R_{a+b}=R_a R_b
 \begin{cases}1& R_a R_b>1/3,\\3& R_a R_b\le1/3.\end{cases}
\]

[R2013](cruces/CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos.lean) usa enteros en unidades de \(10^{-30}\). Para multiplicar se
redondea el extremo inferior hacia abajo y se suma una unidad al
cociente entero en el extremo superior. [R2014](cruces/CodexBAvocetasLosDatosQueSeConservanAlUnirDosSumasDeFases.lean) y [R2015](cruces/CodexBAvocetasLaSumaUnidaConservaTodosLosIntervalos.lean) guardan dos
cotas de la fase final, dos de la suma y una cota inferior de todas
las fases interiores, incluida la inicial. El mínimo permite comprobar
la condición de unión sin visitar cada fase. Si los intervalos no
resuelven el corte, el verificador no acepta la unión.

[R2016](cruces/CodexBAvocetasUnaListaDeUnionesVerificaUnaSumaLarga.lean) compone las instrucciones. Cada par de índices toma dos
tramos ya calculados, contando desde el más reciente. Se empieza con
el tramo unitario. [R2017](cruces/CodexBAvocetasUnaComparacionConElUltimoTerminoYLaSiguienteFecha.lean) verifica que la suma aún cabe y que al
añadir una fecha ya no cabe. [R2018](cruces/CodexBAvocetasCincuentaYTresUnionesYCientoVeintidosParaLasDosFronteras.lean) ejecuta las dos listas por
`decide +kernel`. El método usado para proponer una lista no entra
como hipótesis de su prueba.

## Contraste directo

El primer programa recorre 52 733 408 posiciones sin uniones. Duplica
los extremos de la fase y, cuando se supera uno, divide por tres con
redondeo dirigido. Si los extremos no deciden el lado, termina con
error. El segundo regenera las dos listas literales de [R2018](cruces/CodexBAvocetasCincuentaYTresUnionesYCientoVeintidosParaLasDosFronteras.lean) y coteja
los intervalos con el recorrido, también para seis casos pequeños.

```sh
python3 -I -B control/CodexBAvocetasSumaPorVisitas.py --distancias 1 2 3 4 6 10 24580 12000004 --pasos 52733408 --decimales 30 --salida /tmp/suma.csv
cmp /tmp/suma.csv evidencia/CodexBAvocetasSumaPorVisitas.csv
python3 -I -B control/CodexBAvocetasSumaPorUniones.py --censo /tmp/suma.csv --lean cruces/CodexBAvocetasCincuentaYTresUnionesYCientoVeintidosParaLasDosFronteras.lean
```
