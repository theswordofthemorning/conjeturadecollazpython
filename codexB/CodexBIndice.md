# Codex B · Índice para Astra y Omar

20 de diciembre de 2026 · HP · [Estado de fase 4](../depuracion/fase4_20261218/ESTADO.md)

Mapa \(T(x)=x/2\) en par, \((3x+1)/2\) en impar. Raíz →
6800 padres \(x=r+589824t\) → subfamilias por bits y tritos de t.
El corte principal usa 373 bits, fecha 389, y de 0 a 14 tritos.
Una parte por mil millones equivale a \(10^{-9}\) del padre.

## Qué mueve el porcentaje

* [Dieciséis tritos internos en 49](CodexBDieciseis/CodexBDieciseis.md).
  La garantía mínima a 14 tritos sube a 99,999955747328 %. Mejoran
  los 102000 pares de padre y nivel. Quedan [446 pendientes](CodexBDieciseis/CodexBPendientes16.csv),
  el peor en 262143. [Comprobación breve](CodexBDieciseis/CodexBRecibo16.py).

* [Conservar la posición del vecino hasta 49](CodexB49/CodexB49.md).
  Se toma el mínimo por signo en cada pieza de 33 bits de t y se vuelve
  a las columnas de 20. El peor a 14 tritos baja a 442,932223433
  abiertas por mil millones, en el padre 262143.

* [Límite de altura para cálculos grandes](CodexBDieciseis/CodexBAltura.md).
  Al conservar sólo 36 pesos por fecha, con las salidas superiores
  pendientes, se pierde menos de 0,000004377 por mil millones.

* [Los 6354 con doce tritos de t](CodexBPlena/CodexBPlena.md).
  En los 6795 padres de peso inicial menor que 16 se prolonga la
  lectura interna a 15. Cruzan 288303 y 336039 a doce y trece.

* [Dos pruebas por signo](CodexBIntermedia/CodexBIntermedia.md). A
  fecha 36 el peor saldo mixto baja a 442,999632 por mil millones.
  En 32230 prefijos el signo permite bajar del menor de los dos totales.

* [Los cinco en 36](CodexB36/CodexB36.md). Con tope 15 coinciden
  las 100590 firmas de Astra. Mejora el piso mixto al 99,999955678379 %
  sin cambiar los 6354 padres sobre la meta.

* [Dos cifras sobre la base de trece](CodexBQuince/CodexBQuince.md).
  En los cortes de 23 y 34, con la opción de los avisos, la precisión
  interna 15 da pisos superiores al 99,999952819844 % y al
  99,999955676163 %. Se mantienen 6354 sobre la meta con 14 tritos.

* [Cuatro padres más](CodexBInicial/CodexBInicial.md). Al adelantar
  la precisión en las diez cabeceras con L de peso 14 y 15 se pasa
  de [6350](CodexBPrecision/CodexBTodos.md) a 6354 padres sobre el
  objetivo con 373 bits y 14 tritos. La misma maniobra no rebaja
  los saldos de peso 16 tras las columnas de 34.

* [El padre 176379 supera la meta](CodexBPrecision/CodexB176379.md).
  Con 373 bits y 14 tritos basta la fecha 16 para las columnas y
  la precisión interna 14. Quedan 99,912960585 abiertas por mil
  millones. La cuenta es externa y el visitante izquierdo se verificó
  en Lean para todo t.
* [Un trito interno adicional](CodexBPrecision/CodexBPrecision.md).
  A partir de [F4-307](../depuracion/fase4_20261218/CASAS_TRITOS.md),
  los cinco padres de peso 16 mejoran en los quince niveles. La
  [unión](CodexBPrecision/CodexBUnionCinco14.csv) supera al menos
  99,999952774125 % en binario y 99,999955633213 % con 14 tritos.
  Recuento exacto externo. Reglas locales comprobadas en Lean.
* [El vecino hasta el impar 69](CodexBVecino/CodexBVecino.md).
  Recuento exacto externo en los cinco padres de peso 16, integrado
  en [F4-278](../depuracion/fase4_20261218/PESO_VECINO.md). La cobertura
  mínima con 14 tritos supera el 99,999955582107 %. Quedan pendientes
  en los 6800 padres. El [saldo](CodexBVecino/CodexBUnion300p.csv)
  incluye el solape con la unión anterior.

## Qué limita el método

* [Un corte para los tres pases y la salida a todas las bandas](CodexBImpares/CodexBImpares.md).
  Desde 240 unos en Lean y desde 225 con dos tablas externas. La parte
  de los tres pases por sí sola baja de 416 a 219 con el recuento.
  Al fijar un desplazamiento de relojes de hasta 27, todo encuentro
  de un menor en la racha inicial tras cinco pasos ya ocurre a los cinco.

* [Primera reunión en enteros](CodexBNatural/CodexBNatural.md).
  Prueba escrita y recuento externo cruzado con F4-294. En una ventana
  explícita de enteros, más de 102 por mil millones de **cada** padre
  de peso 16 esperan más de 389 pasos propios. El reloj del visitante
  es arbitrario. El entero puede cambiar con el plazo.
* [Tritos sin límite](CodexBInfinito/CodexBInfinito.md), a partir de
  [los cinco padres de peso 16](CodexBGlobal/CodexBGlobal.md).
  Pruebas escritas y recuentos exactos. En cada uno más de 100
  casillas por mil millones resisten todo árbol finito con los cierres
  indicados. [F4-295](../depuracion/fase4_20261218/LIMITE_RELOJ.md)
  extiende la obstrucción a cualquier plazo finito del origen por casilla.
* [Los 102000 primeros](CodexBPlazo/CodexBPlazo.md). Recuento exacto
  con la prueba escrita de [centros](CodexBCentros/CodexBCentros.md).
  [Dos relojes](CodexBCentros/CodexBRelojes.md) recoge la deducción formal.
* [Salidas repetidas](CodexBSalidas/CodexBSalidas.md). Construcción en Lean
  con datos externos de F4-258. [Extensión de Astra](../depuracion/fase4_20261218/SALIDA_BANDAS.md).

## Cómo se eligieron las preguntas

* [Cuándo se necesita el quinto paso](CodexBQuinta/CodexBQuinta.md).
  En 524287 y 458751 la primera reunión ocurre exactamente en 5
  en más del 90,047 % y del 91,981 % de las dos subfamilias de
  14 tritos indicadas. Se deja libre el reloj del visitante. Hay
  cuatro enteros concretos con recuentos independientes. La
  deducción en Lean usa los barridos como hipótesis.

* [Los nueve visitantes de Frosio en los cinco padres de peso 16](CodexBNueve/CodexBNueve.md).
  Las 28 progresiones tienen testigos simultáneos comprobados en Lean.
  En 262143 tres columnas a 14 tritos tienen primera reunión en 1 y
  nueve visitantes en 23 pasos o menos. Se probaron los topes mínimos
  por dos cálculos externos.

* [Primer encuentro tras una imitación de −17](CodexBDiecisiete/CodexBDiecisiete.md). El cambio al ciclo de −5 explica las fechas 399, 410, 421 y siguientes, con reloj libre del visitante, en una selección común de columnas de cinco padres de cabecera 65519. Un potencial entero separa las vueltas que cuestan demasiado.

* [Principia frente a F4-295](CodexBPrincipia/CodexBPrincipia.md). La construcción H de svenullrich cae en 262143. Comparación con J, la vuelta emparejada de erichou, el mínimo de fase y la ley del reloj. Reproducción independiente de los siete cruces.

* [Reuniones exactas tras la racha inicial y dos pares](CodexBPrincipia/CodexBRacha.md). En el padre 262143, al menos 4679466 de los 4782969 restos a 14 tritos, dentro de la casilla con 373 impares tras el padre, admiten todas las fechas desde 391. Visitante sin límite de pasos. Prueba escrita, dos lemas principales en Lean y recuentos exactos externos.

* [Frecuencia uniforme en intervalos de tritos](CodexBIntervalos/CodexBIntervalos.md).
  Con los centros de F4-314 la pérdida media en N precisiones
  consecutivas es O(A/log N) desde cualquier punto de partida.
  La cota se obtiene sin una tabla de convergencia.

* [Todas las precisiones suficientemente grandes](CodexBEntornos/CodexBEntornos.md).
  En los 6800 representantes de F4-118 la pérdida ternaria conjunta
  es menor que 3,548 por mil millones, usando la verificación publicada
  hasta 2⁷¹. Se obtiene también una versión sólo con F4-317 para 27.

* [Autosimilitud con las dos etiquetas](CodexBEtiquetas/CodexBEtiquetas.md).
  Dos nodos distintos sin pase directo admiten a lo sumo una rama común
  que conserve los bits y las paridades. En las 1051635 posiciones de
  23 y 34 se necesitan 29 bits para distinguir todas las aplicaciones.

* [Control de 34 a 38](CodexBLargas/CodexBLargas.md).
  Cota demostrada en Lean para la inversión ampliada. Contraste
  externo de dos implementaciones en 37411 entradas.
* [Alternar bits y tritos](CodexBMemoria/CodexBMemoria.md).
  En la lectura por prefijos, una máquina finita con certificados
  de espera de orden inferior no cubre las casillas con reserva.
  Prueba en Lean del argumento adaptativo. Aplicación escrita con
  F4-265, F4-288 y F4-295.
* [Cuándo se separan los cinco árboles](CodexBTransportes/CodexBTransportes.md).
  Con los dos tritos del padre y D hasta el corte, los cinco coinciden
  con hasta ocho pasos pares del visitante. Con nueve hay una diferencia
  a siete bits en 54383. Prueba escrita, dos controles externos del
  umbral y separación concreta en Lean.
* [Medición sobre 4096 sorteos](CodexBMargen/CodexBMargen.md) del
  padre 262143 y [efecto de añadir tritos](CodexBCola/CodexBCola.md).
  La cola analítica se prueba por separado de la estimación muestral.
* [Mapa y recuentos hasta F4-259](CodexB259/CodexB259.md).

## Fuentes Lean

Cada ficha separa lo que comprueba el núcleo de los recuentos externos.
Los módulos se compilan en copias locales fuera del laboratorio.

| Resultado | Fuentes |
|---|---|
| Reloj del visitante libre | [Natural](CodexBNatural/CodexBNatural.lean) |
| Precio con tritos arbitrarios | [Corte](CodexBInfinito/CodexBCorteAlto.lean) · [Kraft](CodexBInfinito/CodexBKraft.lean) |
| Visitante mínimo | [Mínimo](CodexBGlobal/CodexBMinimo.lean) · [Energía](CodexBGlobal/CodexBEnergia.lean) |
| Reserva por casilla | [Relojes](CodexBCentros/CodexBRelojes.lean) |
| Vecino | [Desfase](CodexBVecino/CodexBDesfase.lean) · [Enlace](CodexBVecino/CodexBEnlace.lean) · [Tabla](CodexBVecino/CodexBTabla300.lean) · [Casilla](CodexBVecino/CodexBCasilla.lean) |
| Rachas | [Salidas](CodexBSalidas/CodexBSalidas.lean) · [Itera](CodexBSalidas/CodexBItera.lean) |
| Cinco padres homólogos | [Transporte](CodexBTransportes/CodexBTransporte.lean) · [Separación](CodexBTransportes/CodexBSeparacion.lean) |
| Orden adaptativo y memoria | [Bloques](CodexBMemoria/CodexBMemoria.lean) · [Estados](CodexBMemoria/CodexBEstados.lean) |
| Precisión interna | [Precio y saturación](CodexBPrecision/CodexBPrecision.lean) |
| Ventana de inversión | [Ancho](CodexBLargas/CodexBAncho.lean) |
| Padre 176379 | [Visitante y desigualdad](CodexBPrecision/CodexB176379.lean) |
| Avisos de 16 | [Once visitantes y cuatro desigualdades](CodexBInicial/CodexBAvisos.lean) |
| Etiquetas del árbol | [Rigidez y cuatro ejemplos](CodexBEtiquetas/CodexBEtiquetas.lean) |
| Entornos ternarios | [Mínimo de pendiente](CodexBEntornos/CodexBMinimo.lean) · [Coste por clase](CodexBEntornos/CodexBPrecio.lean) |
| Precio con tope 15 | [Límites de peso aplicables](CodexBPrecision/CodexBPrecision.lean) · [Recuento externo](CodexBQuince/CodexBQuince.md) |
| Intervalos de tritos | [Variación](CodexBIntervalos/CodexBVariacion.lean) · [Escalas](CodexBIntervalos/CodexBEscalas.lean) · [Separación](CodexBIntervalos/CodexBSeparar.lean) |
| Cruce por signo | [Intersecciones y particiones](CodexBIntermedia/CodexBInterseccion.lean) |
| Altura de salida | [Recuento de las palabras que cruzan](CodexBDieciseis/CodexBAltura.lean) |
| Rachas y primer encuentro | [Reflejo y salida](CodexBPrincipia/CodexBReflejo.lean) · [Criterio del pase](CodexBPrincipia/CodexBPase.lean) |
| Ciclos de −17 y −5 | [Cambio y fecha](CodexBDiecisiete/CodexBSalto17.lean) · [Potencial](CodexBDiecisiete/CodexBPotencial.lean) · [Corte de precio](CodexBDiecisiete/CodexBPase17.lean) |
| Tres pases y salida en dos bits | [Peso del sufijo](CodexBImpares/CodexBCorteImpar.lean) · [Cota de 240](CodexBImpares/CodexBCota240.lean) · [Tres pases](CodexBImpares/CodexBTresPases.lean) · [Salida conjunta](CodexBImpares/CodexBSalida.lean) · [Cinco pasos](CodexBImpares/CodexBCinco.lean) |
| Nueve visitantes | [Progresiones](CodexBNueve/CodexBNueve.lean) · [252 testigos](CodexBNueve/CodexBTabla9.lean) · [Desplazamiento fijo](CodexBNueve/CodexBCincoJusta.lean) |
| Cuatro primeras reuniones | [Del control de las bajadas al reloj libre](CodexBQuinta/CodexBQuinta.lean) |
