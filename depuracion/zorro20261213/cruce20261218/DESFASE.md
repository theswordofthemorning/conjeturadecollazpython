# Ratón y Leonas · Separar ciclos y fugas en cada padre

[La ley del mínimo](LEY.md) · [Lectura con plazo](VELOCIDAD.md) · [Antecedente en el reloj impar](../victus3_20261218/DESFASE_IMPAR.md) · [Dos lectores](lean/DosMasas.lean)

El antecedente estudiaba los pesos ternarios de primeras visitas en el mapa impar, con una parte escrita que usa un límite de Weaver. Aquí se usa la **densidad natural en la progresión del origen**, la ley de reunión del laboratorio y el perfil de caminos de Banthia. El programa usa el mapa clásico \(C\), con \(C(1)=4\). Los índices son enteros no negativos. Se llama fuga a la ausencia de dos fechas distintas con el mismo valor. En los enteros positivos esto implica abandonar definitivamente cada conjunto finito. Se llama periódica a la componente que desemboca en un ciclo, incluido el de 1.

## Resultado

Para \(m\) mínimo de una componente escribimos \(p_m=\mathrm{atomo}(m)\) y usamos \(p_m=0\) fuera de esos mínimos. Sea \(R(m)\) la propiedad de que la órbita repite. Para cada resto \(r\) módulo \(M_F=589824\),
\[
 P_r=\sum_{m\bmod M_F=r,\ R(m)}p_m,\qquad
 E_r=\sum_{m\bmod M_F=r,\ \neg R(m)}p_m.
\]
Por [DosMasas](lean/DosMasas.lean), \(\mathrm{carga}(r)=P_r+E_r\) y
\(p_1+\sum_{r\in\mathrm{padres}}P_r+\sum_{r\in\mathrm{padres}}E_r=1\). Cada parte es positiva si y solo si existe un mínimo de ese tipo en el resto. La propiedad \(R\) es común a una componente porque equivale a reunirse con algún punto periódico. En los 6800 padres un mínimo periódico desembocaría necesariamente en otro ciclo, pues 1 ya es el mínimo de su propia clase. Retirar \(r\) equivale a probar \(P_r=E_r=0\).

**Qué aporta la prueba.** Hay dos programas de prefijos con la misma ley límite conjunta para el mínimo y el tipo. Se admite elegir una pregunta cualquiera sobre el par de respuestas después de fijar la muestra. Las estimaciones son uniformes incluso para las [progresiones variables admitidas](PROGRESIONES.md). Se obtienen por separado los dos límites anteriores. Queda por probar su anulación. Para un resto concreto no se presupone que una muestra finita esté cerca del límite.

## Relojes y programas

Póngase \(\ell(y)=\lfloor\log_2 y\rfloor\) para \(y>0\), \(\ell(0)=0\), y
\[
 h=\ell(\ell(y)),\qquad
 a=\lfloor 7.2282\,\ell(y)\rfloor,\qquad
 b=\lceil 7.2283(\ell(y)+1)\rceil,\qquad
 s=b-a+2h .
\]
La etiqueta \(m\) es la [respuesta del lector](VELOCIDAD.md) con profundidad \(h\) y plazos \(b,h\), primero desde \(y\), después desde el candidato. La respuesta vacía es 0. Para el segundo campo se permiten los dos programas siguientes.

* **Directo.** Registrar si hay dos valores iguales entre las fechas 0 y \(b+h+1\) de \(y\). El programa no usa la etiqueta para decidir este campo.
* **Destino móvil.** Elegir cualquier \(k\ge s\) y registrar si \(C^k m\) está entre las fechas 0 y \(b+h\) de \(y\). El primer programa se llama `Desfase.repitio` en [SalidaReal](lean/SalidaReal.lean) y el segundo `Desfase.ciclo` en [DosPerfiles](lean/DosPerfiles.lean).

### Un conjunto de aciertos simultáneos

La muestra es buena en \(y\) si la etiqueta es el mínimo real de su componente, el lector de plazos \(a,h\) devuelve 0 y, en caso de repetición de \(m\), ya hay dos fechas iguales en valor entre 0 y \(h\) desde \(m\).

Las dos primeras propiedades tienen densidad uno por los dos lados del perfil. Para la tercera, fíjese el corte de aterrizaje \(H=2^{312j}\). Si se alcanza un \(z<H\), el mínimo correcto es a lo sumo \(z\). Existe una fecha \(L(H)\) que exhibe la repetición de **todos** los repetitivos por debajo de \(H\), por finitud. Para \(y\) suficientemente grande, \(h\ge L(H)\). [ClasificaDesfase](lean/ClasificaDesfase.lean) aplica `Longitud.perfil` e interseca los tres conjuntos. Esta argumentación no da un algoritmo para conocer \(L(H)\).

### Identidad exacta de desfase

En una muestra buena hay \(i\le b, j\le h\) tales que \(C^i y=C^j m\). La respuesta vacía temprana obliga a \(i>a\) para **toda** reunión con \(j\le h\). Ahora se considera **cualquier** \(k\ge h\).

1. Si \(m\) no repite, de \(C^t y=C^k m\) se obtiene \(C^{i+k}m=C^{t+j}m\), por tanto \(t+j=i+k\). Una visita siempre existe, en \(i+k-j\), y es única. Cumple
\[
 a+k<t+h,\qquad t\le b+k.
\]
2. Si \(m\) repite, sean \(u<v\le h\) dos fechas iguales en valor. Restando \(v-u\) tantas veces como haga falta se ve que \(C^k m\) aparece en el tramo de \(j\) a \(j+h\) y también en el de 0 a \(h\). La primera visita desde \(y\) cumple
\[
 a<t\le b+h.
\]
Por eso, al elegir \(k\ge s\), las dos bandas quedan separadas. La misma reducción de fecha aplicada a \(j+h+1\) da un término anterior del tramo que empieza en \(j\), luego los índices de \(y\) muestran una repetición dentro del plazo directo. La demostración en [DesfaseClase](lean/DesfaseClase.lean) no limita el tamaño de \(k\) por arriba.

### Uniformidad y qué decide una respuesta finita

En todos los puntos buenos, ambos programas dan el par verdadero \((m,R(m))\), simultáneamente para todas las fechas autorizadas. Para toda pregunta, el error adicional respecto de preguntar sobre la etiqueta con tipo verdadero está acotado por la frecuencia del complemento del conjunto bueno. Sumando el error en variación total de la etiqueta se obtiene la afirmación [LeyDesfase.conjunta](lean/LeyDesfase.lean), en el espacio de nombres `Desfase`.

En \(y>0\) el programa directo permite además tres respuestas calculables sin etiqueta. Se busca 1 hasta \(b+h+1\). Si se ve, la llegada es cierta. Si no se ve y se detecta una repetición, se ha encontrado otro ciclo, pues todo valor futuro ya aparece en el prefijo. Si no se ve ninguno de esos dos hechos, el caso está **abierto**. [TresResultados](lean/TresResultados.lean) prueba que los límites de las tres proporciones son \(p_1,\sum P_r,\sum E_r\), respectivamente, usando la partición por mínimos. En el código 0 es fijo y queda fuera del dominio positivo. Una sola aparición de 0 al comenzar una muestra no altera los límites. El nombre `ciclo` del programa de destino móvil designa una lectura y por sí solo carece de la garantía directa de `repitio`.

## Test finito de recuento por componentes

Sea \(P\) una propiedad estable por reunión, \(V(y)\) cualquier certificado con \(V(y)\Rightarrow P(y)\). Sea \(S_X\) el conjunto de mínimos \(m\le X\) que incumplen \(P\). Con \(H(X)=2^{423509}\lfloor(3X+1)/2\rfloor\) y \(N\ge2^{840164}\lfloor(3X+1)/2\rfloor\),
\[
 |S_X|\,N\le H(X)\#\{y<N:\neg V(y)\}.
\]
Para \(Mi+r,\ 0\le i<N\) hay que duplicar el factor derecho y añadir `Hasta` de [Retiro finito](RETIRO_FINITO.md) con **\(C_0=1\)** y precio \(H(X)\). La razón es que la pertenencia a la clase se traslada íntegra por reunión, sin trasladar una fecha. Cada mínimo tiene suficientes visitantes, las clases son disjuntas y en cada una de ellas falta el certificado. [CuentaEstable](lean/CuentaEstable.lean) y [PruebaEstable](lean/PruebaEstable.lean). Si el lado derecho es estrictamente menor que \(N\), todo positivo hasta \(X\) cumple \(P\). Esto se aplica a la repetición o a la llegada a 1 con cualquiera de los certificados directos correspondientes. Elegir plazos distintos por origen sigue siendo válido si el certificado siempre es suficiente.

## Controles

[PagosPrueba.lean](control/PagosPrueba.lean) y [desfase.py](control/desfase.py) coinciden en las [25 filas](evidencia/eval_pagos.csv) de relojes, clasificación, cardinal, altura y pagos de [Futuro](FUTURO.md). Se incluyó el caso exterior \(y=0\). El [contraste de las dos lecturas](evidencia/desfase.csv) usa datos del intervalo ya probado por [Desde128](lean/Desde128.lean). Son dos muestras **con solape**. No se suman.

| Muestra | Se ve 1 | Otra repetición sin 1 | Abiertos al corte | Concuerdan los dos indicadores de repetición | Buenos |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 a 65536 | 39316 | 0 | 26220 | 42205 | 1148 |
| \(r+M_F t\), 6800 padres, \(0\le t<128\) | 287047 | 0 | 583353 | 508900 | 23152 |

Para comprobar el último campo se sabe que el mínimo real es 1 y que la primera repetición desde 1 es en la fecha 3. Los **583353** abiertos de la segunda fila llegan todos a 1. Éste es un control directo contra la extrapolación de prefijos, incluso al usar las fórmulas exactas de los plazos.

```bash
python3 -B -I control/desfase.py --lean evidencia/eval_pagos.csv \
  --padres ../padres_tres_20261215.txt --uniformes evidencia/uniformes.csv \
  --naturales 65536 --periodos 128
```
