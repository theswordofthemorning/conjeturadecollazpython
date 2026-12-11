# Estado para continuar — 10-12-2026

[Premisa](PREMISA_DE_INVESTIGACION.md): buscar la prueba universal de Collatz sin asumirla.

## Arranque del viernes 11

[Plan y revisión editorial de las 510 filas iniciales](depuracion/revision20261210/CIERRE_Y_RUTAS_20261211.md). Empezar por las cinco semillas críticas hasta un millón y levantar su primer descenso estricto a clases enteras. Si subsisten clases, estudiar cómo crece el reloj necesario. Cigarras da una [base común de crecimiento](depuracion/revision20261210/EXPONENTE_DEL_PRIMER_MENOR.md#la-misma-tasa-en-los-dos-conteos-de-imágenes) para las dos sucesiones publicadas.

## Decisión estratégica

La [partición](depuracion/revision20261210/COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos) reduce Collatz a visitas de menores en **cada** entero 3 o 7 mod 12. Se conocen [cruces de progresiones](depuracion/revision20261210/CRUCES_ENTRE_PROGRESIONES.md) y [reuniones en potencias de dos](depuracion/revision20261210/CITAS_EN_POTENCIAS_DE_DOS.md). Falta cubrir cada destino.

En [ventanas fijas](depuracion/revision20261210/VENTANAS_SIN_MENORES.md) quedan infinitos destinos convergentes sin menor visible. Para H=3, D=18, [ocho cifras ternarias](depuracion/revision20261210/RELOJ_DEL_PRIMER_TRIT_LIBRE.md) conservan el cuarteto y nueve el óptimo de A=3 mod 24 en la primera referencia. Con siete, [1/81 recibe un menor](depuracion/revision20261210/DENSIDAD_DEL_PRIMER_FALLO.md). El [umbral](depuracion/revision20261210/UMBRAL_DE_LA_RAMPA.md) y la [altura del primer representante](depuracion/revision20261210/ALTURA_DE_LAS_CLASES.md) delimitan el problema de la [holgura](depuracion/revision20261210/HOLGURA_DEL_RELOJ.md).

Toda unidad módulo tres recibe un visitante de A [≤64x+35](depuracion/revision20261210/OPTIMO_DE_LA_PROGRESION.md). Con [817 semillas hasta un millón](depuracion/revision20261210/SEMILLAS_DE_INTERSECCION.md), falta el [descenso estricto](depuracion/revision20261210/ESCALON_SESENTA_Y_CUATRO.md) en las [clases críticas](depuracion/revision20261210/ABUNDANCIA_DEL_ESCALON.md). [Presupuesto inverso](depuracion/revision20261210/PRESUPUESTO_INVERSO_UNIFORME.md).

En 99 999 rutas, [51 120 reciben visita antes del descenso](depuracion/revision20261210/PRIMERA_UNION_CON_MENORES.md). [Cruces](depuracion/revision20261210/PRIMERAS_INTERSECCIONES.md) y [flujo al uno](depuracion/revision20261210/FLUJO_AL_UNO.md). En la [rampa de cuatro divisiones](depuracion/revision20261210/SALIDAS_DEL_CICLO.md) todos reciben visita bajo sus hipótesis. En ≥99,9532 %, la [primera](depuracion/revision20261210/LIMITE_QUINTA_DIVISION.md) llega en 0–18 o en 3b+5. [Ley por palabra](depuracion/revision20261210/LEY_DE_RAMPAS_SIN_VISITA.md).

En [antepasadas ordenadas](depuracion/revision20261210/ANTEPASADAS_ORDENADAS.md) falta el [logaritmo crítico](depuracion/revision20261210/PRESUPUESTO_DE_LAS_ANTEPASADAS.md). El [primer puesto](depuracion/revision20261210/GANANCIA_ANTES_DEL_DESCENSO.md) coincide hasta 4097 impares. Discrepar exigiría [mínimo >31 284 487](depuracion/revision20261210/DESFASE_EN_LA_FUSION.md). En [octavas](depuracion/revision20261210/ANTEPASADA_MINIMA_EN_OCTAVAS.md), ∼cX/K² blancos tienen antepasada menor que y/K hasta K=X^(1/250), [0<c<0,690](depuracion/revision20261210/COLA_EXACTA_GANANCIA.md). [Ramas](depuracion/revision20261210/LEY_DEL_NUMERO_DE_RAMAS.md) de media finita y segundo momento infinito.

[Cigarras](depuracion/revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) da la escala inversa a la raíz. El [primer menor equilibrado](depuracion/revision20261210/EXPONENTE_DEL_PRIMER_MENOR.md) tiene tasa 0,9762918832… y prefactor abierto. [Condicionamiento por descenso](depuracion/revision20261210/DESCENSO_Y_PRIMER_MENOR.md). En −5 falta la [anchura](depuracion/revision20261210/RELOJ_DE_DISCORDANCIAS.md) en las [fronteras](depuracion/revision20261210/FRONTERAS_DE_EXPONENTES.md).

## Resultados y límites

- **Gao.** [Tejonas](depuracion/gao20260920/Tejonas.md), [Hienas](depuracion/gao20260920/Hienas.md) y [antecedentes cuantitativos](depuracion/revision20261209/LECTURAS.md).
- **Pandas.** [ρ<19/16 en fuga](depuracion/revision20261209/PANDAS_FUGA.md); alcanzar 4/3 exigiría [E(x)>1910 millones·ln x](depuracion/revision20261209/PANDAS_RELOJ_EXTREMO.md).
- **Frinkle–Nikzad.** [Pingüinas](depuracion/revision20261209/FRONTERA_CARGA.md) y [Flamencas](depuracion/revision20261209/VENTANAS_CARGA.md) acotan ocupaciones y rachas. La [mayoría local](depuracion/revision20261210/MAYORIA_LOCAL_Y_PIEZAS.md) alcanza radios Y^o(1). Falta la [media por carga exacta](depuracion/revision20261209/LONGITUDES_PIEZAS.md).
- **Vicuñas.** El cuarto visita en [menos de 1 % para t≥512](depuracion/revision20261209/RADIO_ANTES_DEL_DESCENSO.md); hay [construcción para todo t≥3](depuracion/revision20261210/VISITA_CONSTRUIDA.md).
- **Menor contraejemplo.** [Triángulos](depuracion/revision20261209/ADELANTO_TRIANGULAR.md) en 122 y 330. El [inventario a 32](depuracion/revision20261209/INVENTARIO_POR_CANDIDATO.md) y la [sincronía a 18](depuracion/revision20261209/ALUMNOS_SINCRONOS.md) dan dos cribas. La segunda descarta otro 4,8833 %. [Antecedentes](depuracion/revision20261209/AUDITORIA_EXTERNAS.md).
- **Certificación.** Desde v₃(m)=166, [≤1 por millón](depuracion/revision20261209/VISITAS_POR_VALORACION.md) admite visita al primer paso. [Coste de Wren](depuracion/revision20261209/COSTO_PRIMER_PASO.md) en W=20, Lean hasta W=16.
- **Garner/Wu.** [Alpacas](depuracion/garner20260926/Alpacas.md) da rachas convergentes largas y altas. Wu 2 demostrado. [Wu 1](depuracion/gao20260920/formal/WuEnunciado.lean) equivale a convergencia en densidad 1. [Altura T](depuracion/gao20260920/formal/AlturaT.lean) certificada; falta el [impreso](papers/revision20260927/cnki_wu_20261017.md).
- **Ocelotas.** [Primer cruce hasta 13 132](depuracion/cst20260930/PLAZO_UNIFORME.md) en Lean para n≥2. 301 993 usa censo local y 10 439 860 590, cobertura externa. [83 rachas](depuracion/cst20260930/revision_rozier_20261016/REVISION.md) requiere LMN o Rhin y cobertura externa.
- **Perdices.** [Colisiones](depuracion/perdices20261007/COLISIONES.md) da recíprocos sumables y producto divergente en órbitas positivas inyectivas. [Mínimos](depuracion/perdices20261007/MINIMOS.md) reduce Collatz a MuroB y ausencia de ciclos no triviales. [Condiciones de reapertura](depuracion/balance20261025/BALANCE.md#condiciones-para-reabrir-la-búsqueda).

## Frentes abiertos

En Perdices quedan [mezcla excepcional](depuracion/perdices20261025/FRECUENCIAS_TEMPORALES.md), el [reloj P](depuracion/perdices20261007/congruencias_codex20261016/RUTA_CODEX.md), las [concatenaciones](depuracion/perdices20261007/COMPLEJIDAD.md) y las [matrices](depuracion/perdices20261026/CONSTANTES_F_INVERTIBLE.md). El [balance ternario](depuracion/perdices20261025/OBSERVABILIDAD_TERNARIA.md) y 1391 [ventanas](depuracion/perdices20261007/congruencias_codex20261016/VENTANAS_SIMULTANEAS.md) admiten 23.

[Judas/J2](depuracion/judas20261016/J2_MECANISMOS.md), [YAH](depuracion/judas20261016/escalera/yah/INFORME_YAH.md) y [Nashida](depuracion/ccchallenge20261019/NASHIDA_ANALIZAR.md) conservan sus límites. En Riemann/Alpöge el [reloj modular](depuracion/exploracionriemann20261122/RETORNOS_CON_TRES_DIVISORES.md) fuerza tres divisores. La [compresión](depuracion/exploracionriemann20261122/COMPRESION_POR_ESCALAS.md) deja ≤238X^(19/20) [alturas excepcionales](depuracion/exploracionriemann20261122/UMBRALES_PUROS.md).

## Revisión y publicación

[Pendientes humanos](gaopendientes.md), [prioridad](papers/revision20260927/REVISION.md) y [Rozier](depuracion/cst20260930/revision_rozier_20261016/PLAN_RESPUESTA.md). [Manuscritos I–III](papers/README.md) y [expediente JAR](papers/jar/LEEME.md). [IV en Zenodo](https://doi.org/10.5281/zenodo.25028197). [Qeios](papers/qeios/LEEME.md) retirado. [Palomar](papers/palomar/LEEME.md) verifica Gao. [Minería](mineria.md) registra los cuatro preprints publicados y las dos fichas OEIS a la espera de cupo. Omar autorizó este cierre de Git con las fichas en espera.

## Evidencia y conservación

[Mapa](depuracion/mapa20261011/MapaDependenciasComplex.html) con 74 nombres, 135 piezas, nueve ramas y 188 relaciones. «Rama actual» abre la cobertura de Vicuñas. [Registro](depuracion/coherencia20260913/registro.json):
511 filas, 395 demostradas, 94 medidas, 13 conjeturadas y nueve refutadas. De la fila histórica 71 se excluye la supresión retirada.

[Controles del balance](depuracion/balance20261025/evidencia.json), [Ocelotas](depuracion/cst20260930/evidencia_rozier.json), [Perdices](depuracion/perdices20261007/congruencias_codex20261016/evidencia_sesion.json) y [altas previas a la reorganización](depuracion/revision20261210/evidencia_registro_cigarras.json). [Casa](depuracion/casa20261005_recuperada/RECUPERACION.md) y [conciliación](depuracion/jinetas20261010/CONCILIACION.md) conservan dos huellas pendientes.

[Auditoría de parada](depuracion/perdices20261026/AUDITORIA_RUTA.md):
no declarar agotamiento. Retomar Perdices con F singular, A=B no escalar o ausencia de conexión. No ampliar timeouts.
