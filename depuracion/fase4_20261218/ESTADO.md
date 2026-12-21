# Estado de la fase 4

[Método](../../FASE_4_NIVELES_DE_ABSTRACCION.md) · [Ensayo y reglas de evaluación](PRUEBA.md) · [Cruce de fase 3](../zorro20261213/cruce20261218/README.md)

## Trabajo local · 20 de diciembre de 2026 · F4-365

**Collatz sigue abierta.** Los 6800 padres conservan casos pendientes.
[F4-365](RECIBO_16.md), barrio, marcha 2ª. [Planilla](tandas.json) ·
[Índice de métodos](METODOS.md) · [Balance](BALANCE.md) ·
[Primeros cortes](ANTECEDENTES.md) · [Complex](../mapa20261011/MapaDependenciasComplex.html#fase4)

### Pausa tras F4-365

Omar retiró la meta activa. Esperar indicación. Conservar intacto
`codexB/`. Si se retoma, leer sus notas cada 20 tandas propias.
Última lectura tras F4-361, próxima tras F4-381. El **«Modo Omniciente»** y
[las preguntas sobre patrones](../../papers/fase4_20261220/PATRONES.md)
esperan a que la **peor** garantía supere el 99,99999 % en 373 bits
o al cruzar con 14 cifras ternarias. La media no activa el cambio.

### Cobertura de los padres

En \(x=P_r(t)=r+589824t,\ t\ge0\), \(T\) divide los pares por dos y
aplica \((3x+1)/2\) a los impares, también después de 1. Una casilla
cuenta si **todo** miembro mayor que 1 comparte órbita con un
positivo menor, a fechas libres. Se fija \(t\bmod 2^{373}\) y en
el cruce también \(t\bmod3^{14}\).

* [F4-162](PENDIENTE.md) acredita más del 99,9999509 % en Lean.
  [F4-218](IGUALES.md) incorporó los encuentros a igual peso y fecha.
* [Retornos del vecino](VUELTA_VECINA.md), [avisos anteriores a 16](AVISO_PREVIO.md),
  [dos destinos y un signo](UN_SIGNO.md) y [F4-241](TRES_ESTADOS.md)
  mejoran los padres. [F4-255](CORTE_TERNARIO.md),
  [F4-278](PESO_VECINO.md), [F4-307](CASAS_TRITOS.md),
  [F4-311](CORTE_DOS_PASOS.md) y [F4-331](QUINCE_INTERNA.md)
  descuentan solapes. [F4-332](RECIBO_49.md) y [F4-362](RECIBO_16.md)
  incorporan los saldos de Codex B. Pisos **99,999952893626 %**
  y **99,999955747328 %**. Peores 65535 y 262143.
  Media mixta de B superior al 99,999996228052 %.
  [Balance externo](evidencia/recibo16/balance.csv) y Lean parcial.
  Superan la meta 6340 y 6354 padres.
* [F4-258](FIN_DE_RACHA.md) usa pases directos o a ambos lados
  con árboles binarios finitos. [F4-261](CEROS_AISLADOS.md),
  [F4-265](ARBOL_COMUN.md) y [F4-271](SALIDA_BANDAS.md) dan
  ramas abiertas de dimensión máxima para esta criba.
* [F4-288](RELOJ_NATURAL.md) transfiere la espera a intervalos
  de enteros con el reloj del visitante libre.
  [F4-295](LIMITE_RELOJ.md) da en cada padre de peso 16 más de
  100 partes por mil millones de casillas con esperas sin tope
  para cualquier número fijo de tritos. Resisten árboles finitos
  de tres pases. Falta garantizar el encuentro en cada entero
  sin imponer fecha tope en la casilla.

### El menor superviviente de cada padre

En la criba con signo de [F4-59](CEROS.md) escribir
\(m_r(K)=\min\{t\ge0:\mathrm{ciclo}(r,t,K)\ne\mathrm{none}\}\),
con fecha \(16+K\). [Siempre existe](lean/CasillasAbiertas.lean) y
[el rechazo es definitivo](lean/ColaCeros.lean).
[F4-224](GIRO_MINIMO.md) registra 121638 entradas hasta 373.
El primer aumento común es en 672. Lean verifica cada último
rechazo y descenso. La minimalidad usa dos cálculos externos.
Crecer sin límite en todos los padres equivale a Collatz.

[F4-275](MINIMOS_ABIERTOS.md) obtiene también el primer parámetro sin
cierre por ningún árbol binario finito, a quince precisiones.
[F4-282](SALDO_MINIMOS.md) alcanza el primer hueco en cada nivel.
[F4-302](FECHA_DOBLE.md) separa esperas sin tope y el orden máximo
de la cola. Catorce familias ya cubiertas carecen de plazo uniforme.
[F4-315](CIMAS_PRECIO.md) caracteriza la fuga por el orden de
la cola en todas las progresiones alrededor del mismo entero.
[F4-319](PRIMER_GLOBAL.md) obtiene el primer entero global con
\(H>389\), 1200991791 con \(H=397\).
[F4-341](MEDIA_MINIMOS.md) ahorra una potencia en la media de
mínimos relativos. [F4-346](CAMBIO_FLECHAS.md) y
[F4-349](CLASE_Y_RELOJ.md) separan leyes de H y clases.
[Los enlaces](PUENTE_ESCALA.md) dan [intervalos con relojes
idénticos](INTERVALOS_GEMELOS.md) si hay mínimos en las casillas.
[F4-361](PRIMER_PRECIO.md) recupera el primer reloj de precio al
afinar. Coincide con H de 2 a 2788009000. Las posibles diferencias
tienen suma armónica finita. En los 446 pendientes a 14 tritos el primer
avance común del signo es en 528. Para los tres mínimos de
[F4-365](RECIBO_16.md) es en 526 hasta cuatro tritos y en 520 desde cinco.

### Cruces de diciembre

* [Cruce local con Banthia](../zorro20261213/cruce20261218/CIERRE.md#segunda-pasada-local-completada)
  completo. Coincidieron 24108 filas, sin `sorryAx` en 1961 consultas.
* [Cerdá](RACHAS_MIXTAS.md) · [Rachas y reloj](RACHAS_Y_RELOJ.md) ·
  [Winkler](VISITAS_CRITICAS.md) · [Ciclos y encuentros](CICLOS_Y_ENCUENTROS.md).
  Conservar las hipótesis externas de descenso y retornos.

### Criterios que siguen disponibles

* [Descenso y casillas](CASILLAS.md) · [Socios libres](SOCIOS_LIBRES.md) ·
  [Mayoría](MAYORIA.md) · [Bandas](BANDAS.md) · [Producto](PRODUCTO.md).
* [F4-102 a F4-105](INVERSA.md) prueban en Lean la equivalencia con
  la LeyDeOmar. Para cada precisión falta demostrar la existencia
  de una fecha común a todos los destinos. La [tabla](evidencia/104.csv)
  llega a \(q=2^{20}\).
* [F4-106 a F4-108](FLUJO.md) separan los aportes de ciclos
  y clases de fuga. La igualdad del producto límite a \(4/3\)
  equivale a Collatz. Prueba escrita.

[Borrador del producto](PAUSA_PRODUCTO.md) pendiente de la suma por residuos y de la cola infinita.
