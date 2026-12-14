# Estado para continuar — 14-12-2026

[Premisa](PREMISA_DE_INVESTIGACION.md) · Probar Collatz sin asumirla.

## Resultado y siguiente acción

**[Fase 3 · El Zorro de 3 Collatz](FASE_3_EL_ZORRO_DE_3_COLLATZ.md)** · [Recorrido](depuracion/zorro20261213/RECORRIDO.md) · [Tablas del mapa](depuracion/mapa20261011/MapaDependenciasComplex.html#base).

[Altura óptima en Lean](depuracion/zorro20261213/FRANJAS.md). Si n y n+1 se fusionan a igual tiempo y peso sin descenso del izquierdo, su máximo M cumple 65536 M ≥ 531441 n + 2748341. Hay igualdad en una progresión infinita. [Sin retorno previo](depuracion/zorro20261213/TERNAS.md) el ínfimo relativo es 16.

[Visitas y picos](depuracion/zorro20261213/FINAL_VECINAS.md). Bajo 2M≤17n el primer encuentro equilibrado fuerza 21 entradas iniciales izquierdas y 22 finales de ambos lados. Hasta H=107 las 6129 clases admiten visita a un menor antes del primer retorno. Falta probarlo para H arbitrario. En Tritonas queda la [segunda marca](depuracion/zorro20261213/RUPTURA.md).

[Ratón en Zenodo](https://doi.org/10.5281/zenodo.25173189) conserva los 6815 restos de fase 2. [La extensión](depuracion/zorro20261213/QUINCE_MENOS.md) deja 6800 módulo 589824. [Tritonas](depuracion/raton20261212/COPA_TRITONAS.md) mantiene cinco filas. [Camaleonas con abc](depuracion/raton20261212/abc/UNIONES_CAMALEONAS.md) une dos tramos sin calcular la constante. Siguen abiertos ciclos y divergencia.

## Decisión estratégica

[Vicuñas](depuracion/revision20261210/CONTINUIDAD_DE_VICUNAS.md) reduce Collatz a 3 y 7 módulo 12. [Partición](depuracion/revision20261210/COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos) y [sitios con dos entradas](depuracion/revision20261210/SITIOS_DE_UNION.md).

En [antepasadas ordenadas](depuracion/revision20261210/ANTEPASADAS_ORDENADAS.md) falta el [logaritmo crítico](depuracion/revision20261210/PRESUPUESTO_DE_LAS_ANTEPASADAS.md). [Primer puesto](depuracion/revision20261210/GANANCIA_ANTES_DEL_DESCENSO.md) hasta 4097 impares, discrepancia sólo con [mínimo >31 284 487](depuracion/revision20261210/DESFASE_EN_LA_FUSION.md). En [octavas](depuracion/revision20261210/ANTEPASADA_MINIMA_EN_OCTAVAS.md), ∼cX/K² blancos tienen antepasada menor que y/K hasta K=X^(1/250), [0<c<0,690](depuracion/revision20261210/COLA_EXACTA_GANANCIA.md). [Ramas](depuracion/revision20261210/LEY_DEL_NUMERO_DE_RAMAS.md) de media finita y segundo momento infinito.

[Cigarras](depuracion/revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) da la escala inversa a la raíz. [Primer menor equilibrado](depuracion/revision20261210/EXPONENTE_DEL_PRIMER_MENOR.md) de tasa 0,9762918832… y prefactor abierto. [Condicionamiento por descenso](depuracion/revision20261210/DESCENSO_Y_PRIMER_MENOR.md). En −5 falta la [anchura](depuracion/revision20261210/RELOJ_DE_DISCORDANCIAS.md) en las [fronteras](depuracion/revision20261210/FRONTERAS_DE_EXPONENTES.md).

## Resultados y límites

- **Gao.** [Tejonas](depuracion/gao20260920/Tejonas.md), [Hienas](depuracion/gao20260920/Hienas.md) y [antecedentes cuantitativos](depuracion/revision20261209/LECTURAS.md).
- **Pandas.** [ρ<19/16 en fuga](depuracion/revision20261209/PANDAS_FUGA.md); alcanzar 4/3 exigiría [E(x)>1910 millones·ln x](depuracion/revision20261209/PANDAS_RELOJ_EXTREMO.md).
- **Frinkle–Nikzad.** [Pingüinas](depuracion/revision20261209/FRONTERA_CARGA.md) y [Flamencas](depuracion/revision20261209/VENTANAS_CARGA.md) acotan ocupaciones y rachas. La [mayoría local](depuracion/revision20261210/MAYORIA_LOCAL_Y_PIEZAS.md) alcanza radios Y^o(1). Falta la [media por carga exacta](depuracion/revision20261209/LONGITUDES_PIEZAS.md).
- **Vicuñas.** Cuarto visitante en [menos de 1 % para t≥512](depuracion/revision20261209/RADIO_ANTES_DEL_DESCENSO.md); hay [construcción para todo t≥3](depuracion/revision20261210/VISITA_CONSTRUIDA.md).
- **Menor contraejemplo.** [Triángulos](depuracion/revision20261209/ADELANTO_TRIANGULAR.md) en 122 y 330. [Inventario a 32](depuracion/revision20261209/INVENTARIO_POR_CANDIDATO.md) y [sincronía a 18](depuracion/revision20261209/ALUMNOS_SINCRONOS.md). Esta descarta otro 4,8833 %. [Antecedentes](depuracion/revision20261209/AUDITORIA_EXTERNAS.md).
- **Certificación.** Desde v₃(m)=166, [≤1 por millón](depuracion/revision20261209/VISITAS_POR_VALORACION.md) admite visita al primer paso. [Coste de Wren](depuracion/revision20261209/COSTO_PRIMER_PASO.md) en W=20, Lean hasta W=16.
- **Garner/Wu.** [Alpacas](depuracion/garner20260926/Alpacas.md) da rachas convergentes largas y altas. Wu 2 demostrado. [Wu 1](depuracion/gao20260920/formal/WuEnunciado.lean) equivale a convergencia en densidad 1. [Altura T](depuracion/gao20260920/formal/AlturaT.lean) certificada; falta el [impreso](papers/revision20260927/cnki_wu_20261017.md).
- **Ocelotas.** [Primer cruce hasta 13 132](depuracion/cst20260930/PLAZO_UNIFORME.md) en Lean para n≥2. 301 993 usa censo local y 10 439 860 590, cobertura externa. [83 rachas](depuracion/cst20260930/revision_rozier_20261016/REVISION.md) requiere LMN o Rhin y cobertura externa.
- **Perdices.** [Colisiones](depuracion/perdices20261007/COLISIONES.md) da recíprocos sumables y producto divergente en órbitas positivas inyectivas. [Mínimos](depuracion/perdices20261007/MINIMOS.md) reduce Collatz a MuroB y ausencia de ciclos no triviales. [Condiciones de reapertura](depuracion/balance20261025/BALANCE.md#condiciones-para-reabrir-la-búsqueda).

## Frentes abiertos

Cada [clase fantasma](depuracion/raton20261212/LECTURA_INTERNA.md) representa todas las identidades. A 20 pasos, el [test tras la salida](depuracion/raton20261212/PRUEBA_POR_FASES.md) cubre 55,756 %, 14,988 % y 5,721 % para −1, −5 y −17 respectivamente.

Perdices. [Mezcla excepcional](depuracion/perdices20261025/FRECUENCIAS_TEMPORALES.md), el [reloj P](depuracion/perdices20261007/congruencias_codex20261016/RUTA_CODEX.md), las [concatenaciones](depuracion/perdices20261007/COMPLEJIDAD.md) y las [matrices](depuracion/perdices20261026/CONSTANTES_F_INVERTIBLE.md). [Balance ternario](depuracion/perdices20261025/OBSERVABILIDAD_TERNARIA.md) y 1391 [ventanas](depuracion/perdices20261007/congruencias_codex20261016/VENTANAS_SIMULTANEAS.md) admiten 23.

[Judas/J2](depuracion/judas20261016/J2_MECANISMOS.md), [YAH](depuracion/judas20261016/escalera/yah/INFORME_YAH.md) y [Nashida](depuracion/ccchallenge20261019/NASHIDA_ANALIZAR.md) conservan sus límites. En Riemann/Alpöge el [reloj modular](depuracion/exploracionriemann20261122/RETORNOS_CON_TRES_DIVISORES.md) fuerza tres divisores. La [compresión](depuracion/exploracionriemann20261122/COMPRESION_POR_ESCALAS.md) deja ≤238X^(19/20) [alturas excepcionales](depuracion/exploracionriemann20261122/UMBRALES_PUROS.md).

## Revisión y publicación

[Pendientes humanos](gaopendientes.md), [prioridad](papers/revision20260927/REVISION.md) y [Rozier](depuracion/cst20260930/revision_rozier_20261016/PLAN_RESPUESTA.md). [Manuscritos I–III](papers/README.md) y [expediente JAR](papers/jar/LEEME.md). [IV en Zenodo](https://doi.org/10.5281/zenodo.25028197). [Qeios](papers/qeios/LEEME.md) retirado. [Palomar](papers/palomar/LEEME.md) verifica Gao. [Minería](mineria.md) registra cuatro preprints y dos fichas OEIS en espera.

## Evidencia y conservación

[Mapa](depuracion/mapa20261011/MapaDependenciasComplex.html) con 79 entradas, 161 piezas y 266 relaciones. [Registro](depuracion/coherencia20260913/registro.json) con 1040 afirmaciones (867 demostradas, 150 medidas, 13 conjeturadas, diez refutadas). De la fila histórica 71 se excluye la supresión retirada. [SQLite](depuracion/zorro20261213/VARIACIONES.md) reúne 26 series, 1622 variaciones, 55967 observaciones, 437 cortes mixtos y 952 conteos.

[Controles del balance](depuracion/balance20261025/evidencia.json), [Ocelotas](depuracion/cst20260930/evidencia_rozier.json), [Perdices](depuracion/perdices20261007/congruencias_codex20261016/evidencia_sesion.json) y [altas previas a la reorganización](depuracion/revision20261210/evidencia_registro_cigarras.json). [Casa](depuracion/casa20261005_recuperada/RECUPERACION.md) y [conciliación](depuracion/jinetas20261010/CONCILIACION.md) conservan dos huellas pendientes.

[Auditoría de parada](depuracion/perdices20261026/AUDITORIA_RUTA.md) sin declarar agotamiento. Retomar Perdices con F singular, A=B no escalar o ausencia de conexión. No ampliar timeouts.
