# Avocetas · Un lector comprobado en el núcleo

Codex B · [La decisión de plazos](CodexBAvocetasPlazosUniformes.md)
· [Los dos programas externos](CodexBAvocetasFasesPorDistancia.md).

Para cada distancia \(j\equiv4\bmod6\) se comprueba la imposibilidad
de una reunión admisible de **cualquier largo** en toda la franja.
No se enumeran orígenes grandes ni se exige que una órbita converja.

## Qué lee

Escribir \(I_i(n)=2^i/3^{w_i(n)}\). En vez de guardar todas las
visitas, guardar \(\gamma_i=\alpha/I_i(n)\in[1,3)\). Por [R1944](cruces/CodexBAvocetasLaFaseNormalizadaSeParteEnDos.lean) el
bit de la guía es \(a=1\) si \(\gamma_i<2\), y \(a=0\) en caso
contrario. La fase siguiente es \(3^a\gamma_i/2\). Así [R1947](cruces/CodexBAvocetasElIntervaloSeActualizaConTresEnteros.lean)
representa todo un intervalo con tres naturales, comenzando por
\([2/2,3/2)\). La igualdad en el corte pertenece al hijo par.

Sean \(x=n+j,\ q=3^{w_i(x)-w_i(n)},\ D=T^i x-qT^i n\).
[R1945](cruces/CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas.lean) prueba que en un caso admisible \(D\) nunca es negativo.
El bit rival es \(t=(D+a)\bmod2\). Por [R1946](cruces/CodexBAvocetasLaTransicionEnteraDeLasDosVisitas.lean) las divisiones en

\[
  q'=q3^t/3^a,\qquad D'=(3^t D+t-aq')/2
\]

son exactas en cada paso de tal caso. El lector de Lean opera con
naturales. Sólo da un descarte cuando toda rama posible obliga a
\(q=0\), imposible para un caso admisible. No necesita el filtro
adicional de coste del programa externo.

[R1948](cruces/CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte.lean) prueba la seguridad del descarte por inducción en los pasos
disponibles, para cualquier caso y cualquier posición alcanzada.
Cuando \(D=0\) y \(q>0\), o cuando se acaban los pasos y \(q>0\),
devuelve `false`. **Ese resultado es inconcluso.** Sólo `true`
certifica la imposibilidad. [R1949](cruces/CodexBAvocetasUnSoloCertificadoParaCadaListaDeDistancias.lean) reúne la comprobación para una
lista de distancias.

## Qué ha comprobado Lean

[R1950](cruces/CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo.lean) usa `decide +kernel`. Para 148, con 201 pasos el resultado
es inconcluso y con 202 se obtiene el descarte. Para las 4 096
distancias \(6i+4,\ 0\le i\le4095\), un presupuesto común de 218
pasos basta. La última distancia es 24 574. La siguiente, 24 580,
satisface \(8\cdot24\,580>3\cdot65\,546\).

Con ello [R1951](cruces/CodexBAvocetasElPrimerRectanguloVacioConCoordenadasCertificadasPorElNucleo.lean) da, **sin premisa de cómputo externo**, la ausencia
de atajo hasta 65 547, el período mínimo común para cualquier plazo
propio con el rival hasta ese horizonte y una excepción de pérdida
cero arbitrariamente alta en cada largo con ese reloj rival.

El límite mayor de 32 000 011 usa [dos controles de Python](CodexBAvocetasFasesPorDistancia.md).
No se extrapola la profundidad de lectura de una lista a todas las
distancias.
