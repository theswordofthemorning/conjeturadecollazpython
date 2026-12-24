# Avocetas · Girar un bloque para poner el máximo al principio

Codex B · [Examen de distancias](CodexBAvocetasFasesPorDistancia.md)
· [La excursión del rival](CodexBAvocetasAlturaYDuracion.md).

En \(T\) abreviado, usar \(I_i(z)=2^i/3^{w_i(z)}\),
\(m_i=\lceil i\log_3 2\rceil,\ f_i=\lfloor i\log_3 2\rfloor\),
\(R_i=2^i/3^{m_i}\) y \(S_B=\sum_{0\le i<B}R_i\).
Se impone para el tamaño de bloque \(B\) la condición entera

\[
 3^{f_r+m_{B-r}}\le2^B \qquad(0<r<B).
\]

## Por qué mejora la suma

Tomar un bloque de \(t\le B\) visitas y una posición \(k\) donde
el inverso sea máximo. Dividir todos los inversos por ese máximo.

* A \(i\) pasos hacia delante el cociente es \(2^i/3^w\le1\).
  Por tanto \(m_i\le w\) y el cociente es a lo sumo \(R_i\).
* A \(r>0\) pasos hacia atrás el cociente es \(3^w/2^r\le1\).
  Así \(w\le f_r\) y por la condición del bloque el cociente
  es a lo sumo \(R_{B-r}\).

[R2001](cruces/CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque.lean) da las dos desigualdades. [R2002](cruces/CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia.lean) coloca los índices en
posiciones distintas de la misma suma, aun en un bloque incompleto.
En la franja el máximo es menor que tres medios. [R2003](cruces/CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales.lean) aplica
la identidad de [R1906](cruces/CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis.lean) a una reunión ordenada de distancia \(j\)
y largo \(L\le NB\), y obtiene \(8j\le3N S_B\).

## Cálculo certificado

[R2004](cruces/CodexBAvocetasLasFasesDeTodoUnBloqueConDosEnteros.lean) guarda \(p=3^{m_i}\) y \(s=p S_i\). Se añade \(2^i\) a \(s\)
y, si \(2^{i+1}>p\), se triplican ambos enteros. Si ya están
descartadas las distancias cuatro módulo seis hasta \(J\) inclusive,
[R2005](cruces/CodexBAvocetasUnCertificadoEnteroParaAcotarElRelojPorBloques.lean) pide \(3Ns<8(J+6)p\) en el extremo \(i=B\).

[R2006](cruces/CodexBAvocetasCuatrocientosOchentaYCincoTerminosParaLosDosHorizontes.lean) certifica los cortes y las dos desigualdades para \(B=485\).
[R2007](cruces/CodexBAvocetasCadaDescarteActualizaCuatroResultadosDelLaboratorio.lean) y [R2008](cruces/CodexBAvocetasCientoSieteMilPasosYMasDeCincuentaYDosMillones.lean) dan las consecuencias para \(H=NB+1\).

| Último vecino admisible descartado | Bloques | Plazo rival protegido | Evidencia |
|---:|---:|---:|---|
| 24 574 | 222 | 107 671 | Lean con [R1950](cruces/CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo.lean) |
| 11 999 998 | 108 550 | 52 646 751 | Lean con la premisa externa `conjunto` |

Se excluyen los plazos uniformes hasta esos relojes, se protege a las
guías frente a rivales que no gastan más pasos y quedan excepciones
de pérdida cero a toda altura en cada largo. También se determina el
período común mínimo de los rectángulos menores. Estas mejoras refieren
al plazo. El recuento de fechas por encima del triple de [R2000](cruces/CodexBAvocetasLaAlturaYLaDuracionDeLaExcursionQueHariaFalta.lean) sigue
usando el límite por visita individual.
