# Qué se puede hacer con un tramo finito de V

Codex B · 22 de diciembre de 2026 · R170, R171, R173 y R174  
[La fórmula de cierre](CodexBBuclesDeUves.md) · [Inducción con plazo variable, R172](CodexBInduccionSinPeriodo.md) · [Qué sería una fuga](CodexBMapaRecurrente.md)

Omar propuso mezclar patrones en un tramo y deducir qué tendría
que cumplir para repetirse por inducción. En R165 la fórmula
decide cualquier dibujo cerrado que se le dé. Ahora se pregunta
cuánta libertad queda al imponer **de antemano** una parte tan
larga como se quiera del dibujo.

## El control en el padre 327679

Se fijan seis enlaces, con las dos puntas incluidas. Son los siete
primeros residuos de las uniones del viajero \(327679=P_{327679}(0)\).

```text
53808401  10773836  7670051  11505077  17257616  4314404  485921
```

El tramo tarda 48 pasos del atajo T, con 26 impares. Se completó
de dos maneras hasta volver a la primera etiqueta. En cada caso
se construyó otro viajero que imita el cierre exactamente tres
veces. Ambos conservan las siete etiquetas, los seis enlaces y el
tiempo inicial. Las alturas de sus uniones son distintas.

| Control | Enlaces por vuelta | Pasos de T | Impares | Pares | Primera diferencia de etiqueta en F | Primera llegada a 1 en T |
|---|---:|---:|---:|---:|---:|---:|
| Baja | 163 | 801 | 80 | 721 | 490 | 4783 |
| Sube | 578 | 801 | 628 | 173 | 1735 | 17581 |

En ambas direcciones se pidió una razón mayor que \(2^{20}\)
entre la altura mayor y la menor al comparar los extremos de cada
vuelta. F cuenta enlaces. T cuenta pasos desde la primera unión
al medir una vuelta, y desde el viajero al medir la llegada al 1.
En T entran tanto los pasos pares como los impares, con la primera
división por dos incluida en el paso impar. El control de subida
todavía puede tener bajadas internas.

**Recuento exacto.** [Orígenes completos en hexadecimal](evidencia/CodexBMezclaDeUves.txt)
y [programa](control/CodexBMezclaDeUves.py). Se recorrieron los enlaces
y las órbitas de enteros. En el prefijo se cotejaron también los
ganadores con el árbol inverso literal. La segunda prueba del programa
figura en R174.

Raíz → padre 327679 → 66 bits y 29 tritos para los seis enlaces
iniciales. En cada dibujo de una vuelta se fijan 819 bits y
29 tritos del índice del padre. El dibujo de tres vueltas requiere
\(18+3\cdot801\) bits y 29 tritos. Fijar el lugar exacto de
la ruptura puede aportar información adicional.

```sh
python3 -IB control/CodexBMezclaDeUves.py
```

## R170 · Se puede escribir cualquier palabra entre dos dibujos

Sean \(z(w)\) la unión saliente, \(H=2^{16}3^{47}\),
\(E(w)=z(w)\bmod H\) y \(F\) la [salida única](CodexBRedFuncional.md).
Se fijan dos etiquetas que aparecen en la red y una palabra binaria
arbitraria de longitud k. **Demostrado en Lean.** Hay un tramo de
F desde la primera hasta la segunda, de \(16+k+189\) pasos de T.
En los k pasos centrales aparecen precisamente las paridades dadas.

* Tras 16 pasos desde la primera unión, las copias de R162
  permiten sumar \(3^{47+p}\,t\), con \(p=p_{16}(z(w))\) y
  \(t\ge0\). Por ello se puede elegir cualquier cantidad de bits
  de esta entrada al centro.
* Se elige el lado por el que se llega a la última unión. Es
  \(a=T^{k(v)-1}v\), con paridad \(\varepsilon\). Para conservar la
  etiqueta de v en el extremo basta conseguir
  \(a+2^{17}3^{47-\varepsilon}s\) justo antes del último paso.
  Retroceder cuatro pasos con un impar conserva la posibilidad
  de elegir una unidad módulo tres. Repitiendo \(47-\varepsilon\)
  veces y completando con \(4\varepsilon\) pasos pares se obtiene
  una preimagen y a 188 pasos. Todas las \(y+2^{205}s\) sirven.
* La palabra central fija un resto módulo \(2^k\). El parámetro
  libre restante llega al extremo multiplicado por una potencia
  de tres. Se fija entonces el resto requerido por y módulo
  \(2^{205}\). Queda el último paso, y la entrada por el lado
  correcto garantiza que se termina justo en una marca de F.

[Palabra y retroceso](cruces/CodexBUnTextoLibre.lean#L43) ·
[Ajuste de la marca](cruces/CodexBAjustaLaUltimaUve.lean#L44) ·
[Unión libre](cruces/CodexBCualquierCentro.lean#L59).

También se pueden fijar un dibujo completo antes del tramo y otro
después, sin pagar pasos adicionales por el ajuste. Se usa dos veces
[el pegado de R167](CodexBDosRestosYUnaRuta.md). Las paridades internas
se conservan por la congruencia de R162. Para los dos dibujos de
duraciones L y R queda un tiempo total de \(L+16+k+189+R\).
[Transporte](cruces/CodexBPalabraDelDibujo.lean#L32) ·
[Dos extremos completos](cruces/CodexBPuenteConExtremos.lean#L33).

## R171 · Dos relojes a voluntad

El primer tramo de 16 aporta p impares, el último de 189 aporta
47. Para conseguir P impares y Q pares entre las dos etiquetas,
se escriben en el centro \(P-p-47\) unos y \(Q+p-158\) ceros.
La única condición para aplicar esta construcción es que ambas
cantidades sean no negativas.

**Demostrado en Lean.** Para cualesquiera etiquetas realizadas
bastan \(P\ge63\) y \(Q\ge158\). Son condiciones suficientes.
Si la etiqueta final es la inicial, se puede añadir un número
finito positivo exacto de vueltas del dibujo y una visita posterior
a cualquier viajero elegido de la red.
[Pesos](cruces/CodexBPesosEntreDosUves.lean#L18) ·
[Iteración y destino](cruces/CodexBPesosEntreDosUves.lean#L45).

## R173 · Los dos signos con el mismo tiempo

Dados los dos dibujos y un exponente natural r, se toma
\(i=L+16,\ j=189+R,\ k=2(i+j+r+1)\). En cada una de las dos
construcciones siguientes la desigualdad vale para **todos** los
viajeros que realizan el dibujo completo resultante.

| Centro | Garantía para las uniones de entrada y salida |
|---|---|
| k pares | \(2^r z_{\rm fin}<z_{\rm inicio}\) |
| k impares | \(2^r z_{\rm inicio}<z_{\rm fin}\) |

En la bajada se usa \(T^t z\le2^t z\) fuera del centro. En la
subida se usa \(2^{i+k+j}z_{\rm fin}\ge3^k z_{\rm inicio}\)
y \(9>8\). La duración común vale \(3(L+205+R)+2(r+1)\).
El número de enlaces de F puede ser distinto.

Al elegir como destino la etiqueta de comienzo, sin enlaces
posteriores, ambos dibujos dan vueltas cerradas. Para cada
cantidad finita positiva de repeticiones existe una realización
que da exactamente esas vueltas, cumple la desigualdad en cada
una y alcanza el 1. El viajero original al que se tomó el dibujo
inicial podría tener otro destino.

**Demostrado en Lean.** [Las dos desigualdades](cruces/CodexBDosSignosParaElCentro.lean#L40)
· [Extremos fijados](cruces/CodexBPuenteConExtremos.lean#L63) ·
[Vueltas y llegada al 1](cruces/CodexBDosCierresPorDibujo.lean#L52).

## R174 · Imitar una bifurcación recurrente

Se fija cualquier grupo de b+1 etiquetas con una salida observada.
Hay otra salida posible para ese mismo grupo. Elegidas las dos, se
pueden mostrar ambas en un mismo viaje que alcanza el 1. La separación
d en enlaces de F se puede fijar con

\[
 b+1<d\le L_{\rm primero}+205\le45(b+1)+205\le H2^{45b}.
\]

Aquí el primer dibujo incluye la salida, por tanto tiene b+1
enlaces. Una vez elegidas la pareja y la separación, se fija también
una distancia h entre repeticiones. Para todo N y toda cantidad
finita positiva de apariciones se obtiene un viajero con esa pareja
a partir de una posición posterior a N, a intervalos de h. Se pega
la pareja con centro vacío y se cierra todo el dibujo. Se imita el
cierre las veces necesarias mediante R164.

**Demostrado en Lean.** [La pareja](cruces/CodexBSalidasDeCualquierGrupo.lean#L39)
· [La simulación](cruces/CodexBFalsaFuga.lean#L24) ·
[Imposibilidad de una fecha uniforme para todos](cruces/CodexBFalsaFuga.lean#L45).

**Recuento exacto.** El segundo control del programa fija las seis
primeras etiquetas del ejemplo de 327679. Las salidas elegidas
son \(485921\) y \(1343170516962481845149742986\). El segundo
dibujo empieza 52 enlaces después del primero y la pareja vuelve
cada 107 enlaces. Los seis pares comienzan en las posiciones

```text
(0,52)  (107,159)  (214,266)  (321,373)  (428,480)  (535,587)
```

Una vuelta usa 515 pasos de T. Raíz → padre 327679 → subfamilia
a 533 bits y 29 tritos para una vuelta. El viajero del ensayo
llega al 1 a los 11058 pasos.

### El orden de los cuantificadores

* Para toda cantidad finita de apariciones, se puede construir
  **un viajero que depende de esa cantidad**. Incluso se pueden
  elegir una separación y una pareja que sirvan en todos los ensayos.
* [R166](CodexBMapaRecurrente.md) requiere que, fijado **un solo
  viajero**, las dos salidas aparezcan juntas después de cualquier
  fecha. Una fuga exigiría esto en cada longitud de lectura.

El ensayo deja abierta esa última condición. La comprobación del
paso inductivo necesita algún dato que sobreviva al cambio de escala.
