# Estado de la investigación · 24 de diciembre de 2026

**[Fase 5 · Highway to Hell](fase5.md#las-tres-preguntas).** Astra espera
la indicación de Omar para arrancar. [Las V lejanas, los nueves y las capas](depuracion/fase5_20261221/UVES_Y_NUEVES.md) ·
[Árbol](MapaDeAportacionesEInvestigaciones.html) y [fuentes](MapaDeAportacionesEInvestigaciones.md).

**[Codex B · Avocetas](codexB/CodexBFase5/CodexBAvocetas.md).**
R2160 en pausa. Quedó preparada la [edición de Navidad](papers/navidad_20261225/ZENODO.md). Omar encargó el depósito a Claude.
El [árbol ternario](codexB/CodexBFase5/CodexBAvocetasNumeroDeReglas.md)
decide si bastan \(n\) reglas afines para cubrir una cola de
\(x+2^D3^U t\), con \(U\ge1,\ d\le D\). En cada padre una clase
exige [tres](codexB/CodexBFase5/CodexBAvocetasTresReglasNecesarias.md)
y otra [cinco](codexB/CodexBFase5/CodexBAvocetasCincoReglasNecesarias.md).
En la segunda, el retraso mínimo sube de 166 a 168 cada tres índices.
Quedan abiertos el caso sin presupuesto y R653.
[Criterio de fuga](codexB/CodexBFase5/CodexBAvocetasTodasLasFechas.md) ·
[Doce lotes y SQLite](codexB/CodexBFase5/combinado/README.md) ·
[Recibo Lean](codexB/CodexBFase5/evidencia/CodexBCrucesFase5.txt).

**Collatz abierta.** Siguen los [6800 padres de F4-365](depuracion/fase4_20261218/ESTADO.md).
El [catálogo](README.md#consultar-la-base) reúne 3342 afirmaciones
y conserva las 2893 originales.

[Premisa](PREMISA_DE_INVESTIGACION.md) ·
[Fase 4 y niveles](FASE_4_NIVELES_DE_ABSTRACCION.md) ·
[Métodos](depuracion/fase4_20261218/METODOS.md) ·
[Tandas](depuracion/fase4_20261218/tandas.json) ·
[Complex](depuracion/mapa20261011/MapaDependenciasComplex.html#fase4)

## Qué se ha cubierto

El atajo \(T\) divide el par por dos y lleva el impar a \((3x+1)/2\).
Por inducción basta que cada \(x>1\) tenga un entero \(0<y<x\)
con \(T^j x=T^\ell y\), \(j,\ell\ge0\).

| Datos adicionales del parámetro de cada padre | Cobertura mínima garantizada | Evidencia |
|---|---:|---|
| 373 bits | >99,9999509 % | [F4-162 en Lean](depuracion/fase4_20261218/PENDIENTE.md) |
| 373 bits | >99,999952893626 % | [F4-362, recibo de B](depuracion/fase4_20261218/RECIBO_16.md) |
| 373 bits y 14 cifras ternarias | >99,999955747328 % | [Balance y Lean parcial](depuracion/fase4_20261218/evidencia/recibo16/balance.csv) |
| 373 bits y 50 cifras ternarias | >99,999955784299 % | [Dos cálculos sobre F4-362](codexB/CodexBFase5/CodexBAvocetasCincuentaTritos.md) |

Cada casilla cubierta certifica **todos** sus miembros mayores que 1.
Mejoran los 6800 frente a [F4-218](depuracion/fase4_20261218/IGUALES.md).
Con 50 tritos, el peor es 262143 y la media uniforme supera
el 99,999996228424 %. El 99,99999 % se supera en 6340 padres en
binario y 6354 con estas cotas mixtas.

[F4-295](depuracion/fase4_20261218/LIMITE_RELOJ.md) descarta el
umbral con plazos por casilla para el origen y reloj rival libre.
En cada padre de peso 16, más de 100 partes por mil millones de las
casillas admiten esperas arbitrariamente largas para cualquier número
fijo de tritos. [Recuento](codexB/CodexBGlobal/CodexBGlobal.md) ·
[Transferencia](depuracion/fase4_20261218/RELOJ_NATURAL.md).

## Cruce externo

La [segunda compilación local de Banthia](depuracion/zorro20261213/cruce20261218/CIERRE.md#segunda-pasada-local-completada)
validó los 430 módulos. Coinciden 24108 filas, sin `sorryAx` en
las 1961 consultas de axiomas.

La [cota de ciclos y su aplicación a encuentros](depuracion/fase4_20261218/CICLOS_Y_ENCUENTROS.md)
conservan hipótesis externas. Se cotejaron recibos sin repetir los cálculos de GPU.
Las [siete notas de esperas](depuracion/fase4_20261218/DOS_MARCAS.md),
los trabajos de [Winkler](depuracion/fase4_20261218/VISITAS_CRITICAS.md)
y la [pregunta de Cerdá](depuracion/fase4_20261218/RACHAS_MIXTAS.md)
quedaron contrastados en las fichas.

## Fase 4 en pausa

**Omar retiró la meta activa tras F4-365.**
Quedó pendiente garantizar el mismo origen con esperas sin tope en
la casilla, manteniendo el corte y descontando solapes.
Si se reanuda, respetar `codexB/` y leer
`~/Escritorio/omnisciencia/NOTAS.md` cada 20 tandas propias.
Última lectura tras F4-361, próxima tras F4-381.

Quedan los [mínimos con signo](depuracion/fase4_20261218/GIRO_MINIMO.md)
y [sin cierre](depuracion/fase4_20261218/MINIMOS_ABIERTOS.md) con aumento
común en 672 bits, [dos fechas](depuracion/fase4_20261218/FECHA_DOBLE.md),
[el primero con espera mayor que 389](depuracion/fase4_20261218/PRIMER_GLOBAL.md),
[intervalos gemelos](depuracion/fase4_20261218/INTERVALOS_GEMELOS.md) y
[primer precio](depuracion/fase4_20261218/PRIMER_PRECIO.md).
En los [446 pendientes](depuracion/fase4_20261218/RECIBO_16.md)
el avance común del signo ocurre en 528 bits. Con los socios,
en 526 hasta cuatro tritos y en 520 desde cinco.

**«Modo Omniciente» en reserva.** Las
[preguntas sobre patrones](papers/fase4_20261220/PATRONES.md) esperan a que
el peor padre supere el 99,99999 % en el mismo corte.

El [borrador del producto](depuracion/fase4_20261218/PAUSA_PRODUCTO.md)
conserva la desigualdad abstracta en Lean. Falta auditar la suma por
residuos y la cola infinita. Continúa
vigente [F4-95](depuracion/fase4_20261218/PRODUCTO.md).
La [LeyDeOmar](depuracion/fase4_20261218/INVERSA.md) sigue siendo
una equivalencia. Falta la existencia de fecha para cada precisión.

El [mapa](depuracion/mapa20261011/auditoria_mapa.json) contiene 3342
afirmaciones y 698 piezas conectadas. La [prueba sin conexión](depuracion/mapa20261011/navegacion.json)
pasó en escritorio y móvil. `respuestas.db` conserva capturas literales.

[Balance histórico del 18 y sus enlaces](depuracion/zorro20261213/ESTADO_20261218.md) ·
[Fase 3](FASE_3_EL_ZORRO_DE_3_COLLATZ.md) ·
[Cruce con Banthia](depuracion/zorro20261213/cruce20261218/README.md)
