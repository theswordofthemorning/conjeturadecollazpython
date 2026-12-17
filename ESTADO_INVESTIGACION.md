# Estado para continuar — 17-12-2026

[Premisa](PREMISA_DE_INVESTIGACION.md) · Collatz sin asumirla.

## Fase actual

**[El Zorro](FASE_3_EL_ZORRO_DE_3_COLLATZ.md)** · [Balance](depuracion/zorro20261213/RECORRIDO.md#balance-del-17-de-diciembre) · [Tablas](depuracion/mapa20261011/MapaDependenciasComplex.html#base).

[674 tandas](depuracion/zorro20261213/TANDAS.md#correspondencia-de-las-tandas-del-17-de-diciembre) · [Preguntas](FASE_3_EL_ZORRO_DE_3_COLLATZ.md#tres-preguntas-para-cada-tanda).

[Relevo del 16](depuracion/zorro20261213/RELEVO_PORTATIL.md) · [Visitas](depuracion/zorro20261213/PREFIJO_EXACTO.md) · [Entradas](depuracion/zorro20261213/ENTRADA_FORZADA.md). El [control](depuracion/zorro20261213/CONTROL_LITERATURA.md) distingue mínimos nuevos y antiguos. Falta acotar la [masa de cada mínimo fijo](depuracion/zorro20261213/MASA_LIMITE.md) en ciclos y fuga.

[Copa](depuracion/zorro20261213/UMBRAL_CONOS.md) X^(0,91+o(1)). [Inducción impar](depuracion/zorro20261213/INDUCCION_IMPARES.md), 33336/62522 pendientes (h=20,21, plazo ⌊6h/5⌋). [Regresos](depuracion/zorro20261213/PLAZO_TOTAL.md) desde h=35.

**[Lista](depuracion/zorro20261213/LISTA_TERMINALES.md).** [Distancias](depuracion/zorro20261213/ORIENTACION_ALTURA.md) · [peso](depuracion/zorro20261213/PERIODO_TERMINAL.md). Pandas exige ≥2477 prefijos cíclicos (h=26).

**[Código](depuracion/zorro20261213/PRIMER_CODIGO.md).** [Fallos hasta h+⌊log₂ h⌋−1](depuracion/zorro20261213/DEMORA_LOGARITMICA.md). [Red](depuracion/zorro20261213/RED_DOS_FECHAS.md) E≤3, N≥E. [502/6561 clases](depuracion/zorro20261213/FUENTE_ENTRANTE.md) a [27](depuracion/zorro20261213/TOPE_ENTRANTE.md).

**[Coste uno](depuracion/zorro20261213/FLECHAS_UNITARIAS.md).** [Colas](depuracion/zorro20261213/LEY_UNITARIA.md) 6^(−b)·4^(−j). [Antecesor único](depuracion/zorro20261213/UMBRAL_ENTRANTE.md) hasta tres. [Coste mínimo](depuracion/zorro20261213/PRECIO_ENTRANTE.md) seis sólo en 61 y 142 módulo 243.

**[Caída](depuracion/zorro20261213/CAIDA_MARCAS.md).** [Dos bloques](depuracion/zorro20261213/REGRESO_RAPIDO.md), >X^0,85394455 mínimos, caída <X^0,21000564 y techo >X^1,12 (X grande). [Lean](depuracion/zorro20261213/TODO_BANDA.md) desde X≥2^4194304 para 0,8539 y 0,2101 con [precios](depuracion/zorro20261213/PRECIO_MINIMO.md) distintos ∈(M,16M), picos ∈(2M,72M), M=⌊X^1,12⌋. [Evidencia](depuracion/zorro20261213/evidencia_limpia_banda.txt).

**[Ciclos](depuracion/zorro20261213/CICLO_TECHO.md).** [Cierres](depuracion/zorro20261213/CIERRE_TECHO.md) ↔ ciclos no triviales ([máximos 20 mod 27](depuracion/zorro20261213/MAXIMO_CICLO.md)).

**[Techo hasta 1](depuracion/zorro20261213/DETECTOR_TECHO.md).** H=máx(x,24n+17 por visita a 27n+20 desde fecha 2). [Pico](depuracion/zorro20261213/PICO_ORDINARIO.md) 2(P+1)≤9(H+1), óptimo.

**[Conexión](depuracion/zorro20261213/RED_FINITA.md).** [B(M)=M^β/(log M)^(3/2)](depuracion/zorro20261213/LONGITUD_PREFIJOS.md), β=H₂(log₃ 2). O(B) pasos y [M/24+O(B/log M) componentes](depuracion/zorro20261213/SUMA_PERIODOS.md).

**[Demora](depuracion/zorro20261213/DEMORA_DIADICA.md).** h=⌊log₂M⌋. Θ(B) aislados con [caída en h+1 o h+2](depuracion/zorro20261213/CAIDA_DIADICA.md). [Pico](depuracion/zorro20261213/PICO_POTENCIA.md) Θ(M^(2−log₃ 2)).

**[Mínimos](depuracion/zorro20261213/MINIMOS_ESCALA.md).** K=M/X→∞, KB(X)=o(X). N(X,M)∼c[κ](depuracion/zorro20261213/FACTOR_MARCAS.md)X²/M. [Caída](depuracion/zorro20261213/RELOJ_MINIMOS.md) (14,596675…+oₚ(1))ln K.

**[Visibilidad](depuracion/zorro20261213/VENTANA_MARCAS.md).** [Cruces](depuracion/zorro20261213/RELOJ_CRUCE.md)/[marcas](depuracion/zorro20261213/ALTURA_MARCAS.md). M=⌊X^1,12⌋, >0,017042904559X^0,88 mínimos (X grande).

**[Emparejamiento](depuracion/zorro20261213/EMPAREJAR_FUENTE.md).** [Circuitos y cadena](depuracion/zorro20261213/CADENA_TECHO.md). [Rayo](depuracion/zorro20261213/RAYO_FUENTE.md) ⇔ divergencia.

**[Fuera de circuito](depuracion/zorro20261213/DENSIDAD_CIRCUITOS.md).** [Récords](depuracion/zorro20261213/RECORD_FUENTE.md) · [Cruce](depuracion/zorro20261213/CRUCE_ADITIVO.md). [Fechas](depuracion/zorro20261213/RELOJ_ADITIVO.md) · [Llegadas](depuracion/zorro20261213/PESO_LLEGADA.md). A(X,M)=O(X²/M+X^α/√ln X), α=(1+β)/2.

[liminf A/N>1](depuracion/zorro20261213/ENSAYOS_RECORD.md). [Récords](depuracion/zorro20261213/RECORD_GANANCIA.md) · [ritmo](depuracion/zorro20261213/RITMO_RECORD.md) 0,726329756104… por ln K.

[Separaciones](depuracion/zorro20261213/BLOQUE_INTERMEDIO.md), [testigos](depuracion/zorro20261213/TESTIGO_INTERMEDIO.md) y [omisiones](depuracion/zorro20261213/VENTANA_FLECHA.md). ≥0,807609095740 ln K flechas con alta probabilidad.

[Cadenas](depuracion/zorro20261213/LIMITE_CADENAS.md)/[circuitos](depuracion/zorro20261213/CORTE_CIRCUITO.md), Σℓ^(1/α)=O(M). [Árbol](depuracion/zorro20261213/CORTE_INVERSO.md) · [flecha local](depuracion/zorro20261213/FLECHA_LOCAL.md).

[Reconstrucción](depuracion/zorro20261213/COMPONENTE_LOCAL.md) y [leyes límite](depuracion/zorro20261213/LEY_LONGITUD.md) con medias computables. [>R^0,951 circuitos de ≥0,01969 ln R](depuracion/zorro20261213/INCORPORAR_CADENA.md) para R grande.

[Espaciado](depuracion/zorro20261213/SEPARACION_TERNARIA.md)/[parada](depuracion/zorro20261213/COMPENSA_TERNARIA.md)/[compensación](depuracion/zorro20261213/MOMENTO_TERNARIO.md). [0,3524032414](depuracion/zorro20261213/CONTINUACION_TERNARIA.md)<c<[0,5403433441](depuracion/zorro20261213/MAXIMO_TERNARIO.md).

[Precio](depuracion/zorro20261213/RAZON_PRECIO.md), colas 24cκ/t (terminales), 24cκ/t² (activaciones).

[Primeros precios](depuracion/zorro20261213/DOS_PRECIOS.md)/[tercero](depuracion/zorro20261213/TERCER_PRECIO.md). [Mediana](depuracion/zorro20261213/RANGO_PRECIO.md) 27/16+345/(112X)+O(log X/X²).

**Pendiente de registro.** [Recorridos para H(m)<2m](depuracion/zorro20261213/PRECIO_MITAD.md), [ley por rotaciones](depuracion/zorro20261213/GIROS_MITAD.md) y [error uniforme](depuracion/zorro20261213/MARGEN_GIRO.md). Lean cubre los lemas locales.

**Siguiente paso.** Verificar el argumento de diferencias para ciclos con máximo impar menor que el doble del mínimo. Collatz abierto.

**Gatas y Ratón.** [Tres sitios](depuracion/zorro20261213/TERMINAL.md) en g=2372. Excluir [1907/593](depuracion/zorro20261213/CONTINUACIONES.md), revisar g=2371. [Altura](depuracion/zorro20261213/FRANJAS.md), [visitas](depuracion/zorro20261213/UN_PASO.md) y [prefijo](depuracion/zorro20261213/VISITA_CUATRO.md).

[Umbrales](depuracion/zorro20261213/UMBRAL_35.md), [primera terna](depuracion/zorro20261213/COPA_17.md) y [profundidad común](depuracion/zorro20261213/ARBOL_FINITO.md). [IPP](depuracion/zorro20261213/PRIMERA_RUPTURA.md), [separación dos](depuracion/zorro20261213/PARES_SEPARADOS.md) y [X−1](depuracion/zorro20261213/VECINO_ANTERIOR.md).

## Decisión estratégica

[Vicuñas](depuracion/revision20261210/CONTINUIDAD_DE_VICUNAS.md) reduce a 3,7 mod 12. [Partición](depuracion/revision20261210/COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos) y [sitios con dos entradas](depuracion/revision20261210/SITIOS_DE_UNION.md).

[Antepasadas](depuracion/revision20261210/ANTEPASADAS_ORDENADAS.md) y [logaritmo crítico](depuracion/revision20261210/PRESUPUESTO_DE_LAS_ANTEPASADAS.md). [Primer puesto](depuracion/revision20261210/GANANCIA_ANTES_DEL_DESCENSO.md) hasta 4097 impares, [mínimo >31 284 487](depuracion/revision20261210/DESFASE_EN_LA_FUSION.md). [Octavas](depuracion/revision20261210/ANTEPASADA_MINIMA_EN_OCTAVAS.md) hasta K=X^(1/250), [renovación](depuracion/revision20261210/COLA_EXACTA_GANANCIA.md). [Ramas](depuracion/revision20261210/LEY_DEL_NUMERO_DE_RAMAS.md) E[R²]=∞.

[Cigarras](depuracion/revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) Θ(1/√n). [Primer menor equilibrado](depuracion/revision20261210/EXPONENTE_DEL_PRIMER_MENOR.md) 0,9762918832…, prefactor abierto. [Condicionamiento por descenso](depuracion/revision20261210/DESCENSO_Y_PRIMER_MENOR.md). En −5 falta la [anchura](depuracion/revision20261210/RELOJ_DE_DISCORDANCIAS.md) en las [fronteras](depuracion/revision20261210/FRONTERAS_DE_EXPONENTES.md).

## Resultados y límites

- **Gao.** [Tejonas](depuracion/gao20260920/Tejonas.md), [Hienas](depuracion/gao20260920/Hienas.md) y [antecedentes cuantitativos](depuracion/revision20261209/LECTURAS.md).
- **Pandas.** [ρ<19/16 en fuga](depuracion/revision20261209/PANDAS_FUGA.md). Alcanzar 4/3 exigiría [E(x)>1910 millones·ln x](depuracion/revision20261209/PANDAS_RELOJ_EXTREMO.md).
- **Frinkle–Nikzad.** [Pingüinas](depuracion/revision20261209/FRONTERA_CARGA.md) y [Flamencas](depuracion/revision20261209/VENTANAS_CARGA.md) acotan ocupaciones y rachas. [Mayoría local](depuracion/revision20261210/MAYORIA_LOCAL_Y_PIEZAS.md) alcanza radios Y^o(1). Falta la [media por carga exacta](depuracion/revision20261209/LONGITUDES_PIEZAS.md).
- **Vicuñas.** [Cuarto visitante <1 % para t≥512](depuracion/revision20261209/RADIO_ANTES_DEL_DESCENSO.md). [Construcción para t≥3](depuracion/revision20261210/VISITA_CONSTRUIDA.md).
- **Menor contraejemplo.** [Triángulos](depuracion/revision20261209/ADELANTO_TRIANGULAR.md) 122/330. [Inventario](depuracion/revision20261209/INVENTARIO_POR_CANDIDATO.md), [sincronía](depuracion/revision20261209/ALUMNOS_SINCRONOS.md) y [antecedentes](depuracion/revision20261209/AUDITORIA_EXTERNAS.md).
- **Certificación.** Con v₃(m)≥166, [≤1 por millón](depuracion/revision20261209/VISITAS_POR_VALORACION.md) admite visita inmediata. [Coste de Wren](depuracion/revision20261209/COSTO_PRIMER_PASO.md) en W=20, Lean hasta W=16.
- **Garner/Wu.** [Alpacas](depuracion/garner20260926/Alpacas.md). Wu 2 probado. [Wu 1](depuracion/gao20260920/formal/WuEnunciado.lean) equivale a convergencia en densidad 1. [Altura](depuracion/gao20260920/formal/AlturaT.lean). Falta el [impreso](papers/revision20260927/cnki_wu_20261017.md).
- **Ocelotas.** [Cruce 13 132](depuracion/cst20260930/PLAZO_UNIFORME.md) en Lean desde 2. 301 993 local, 10 439 860 590 externo. [83 rachas](depuracion/cst20260930/revision_rozier_20261016/REVISION.md) requiere LMN o Rhin y cobertura externa.
- **Perdices.** [Colisiones](depuracion/perdices20261007/COLISIONES.md) da recíprocos sumables y producto divergente en órbitas positivas inyectivas. [Mínimos](depuracion/perdices20261007/MINIMOS.md) reduce Collatz a MuroB y ausencia de ciclos no triviales. [Condiciones de reapertura](depuracion/balance20261025/BALANCE.md#condiciones-para-reabrir-la-búsqueda).

## Frentes abiertos

[Clases fantasma](depuracion/raton20261212/LECTURA_INTERNA.md) y [test tras la salida](depuracion/raton20261212/PRUEBA_POR_FASES.md) para −1, −5 y −17.

Perdices. [Mezcla excepcional](depuracion/perdices20261025/FRECUENCIAS_TEMPORALES.md), [reloj P](depuracion/perdices20261007/congruencias_codex20261016/RUTA_CODEX.md), [concatenaciones](depuracion/perdices20261007/COMPLEJIDAD.md) y [matrices](depuracion/perdices20261026/CONSTANTES_F_INVERTIBLE.md). [Balance ternario](depuracion/perdices20261025/OBSERVABILIDAD_TERNARIA.md) y 1391 [ventanas](depuracion/perdices20261007/congruencias_codex20261016/VENTANAS_SIMULTANEAS.md) admiten 23.

[Judas/J2](depuracion/judas20261016/J2_MECANISMOS.md), [YAH](depuracion/judas20261016/escalera/yah/INFORME_YAH.md) y [Nashida](depuracion/ccchallenge20261019/NASHIDA_ANALIZAR.md) siguen abiertos. Riemann/Alpöge. El [reloj modular](depuracion/exploracionriemann20261122/RETORNOS_CON_TRES_DIVISORES.md) fuerza tres divisores. [Compresión](depuracion/exploracionriemann20261122/COMPRESION_POR_ESCALAS.md) deja ≤238X^(19/20) [alturas excepcionales](depuracion/exploracionriemann20261122/UMBRALES_PUROS.md).

## Revisión y publicación

[Pendientes](gaopendientes.md) · [prioridad](papers/revision20260927/REVISION.md) y [Rozier](depuracion/cst20260930/revision_rozier_20261016/PLAN_RESPUESTA.md). [Manuscritos I–III](papers/README.md) y [expediente JAR](papers/jar/LEEME.md). [IV en Zenodo](https://doi.org/10.5281/zenodo.25028197). [Qeios](papers/qeios/LEEME.md) retirado. [Palomar](papers/palomar/LEEME.md) verifica Gao. [Minería](mineria.md) pendiente (4 preprints, 2 OEIS).

## Evidencia y conservación

[Mapa](depuracion/mapa20261011/MapaDependenciasComplex.html) · [481 piezas y 1082 relaciones](depuracion/mapa20261011/auditoria_mapa.json). [2625 afirmaciones](depuracion/coherencia20260913/registro.json) (2037 demostradas, 565 medidas, 13 conjeturadas, diez refutadas). [SQLite](depuracion/zorro20261213/VARIACIONES.md) con 329 series, 9191 variaciones y 6941 cruces A/B/C/D.

[Balance](depuracion/balance20261025/evidencia.json), [Ocelotas](depuracion/cst20260930/evidencia_rozier.json), [Perdices](depuracion/perdices20261007/congruencias_codex20261016/evidencia_sesion.json) y [altas anteriores](depuracion/revision20261210/evidencia_registro_cigarras.json). Dos huellas pendientes en [Casa](depuracion/casa20261005_recuperada/RECUPERACION.md) y [conciliación](depuracion/jinetas20261010/CONCILIACION.md).

[Perdices](depuracion/perdices20261026/AUDITORIA_RUTA.md) sin agotamiento. Retomar con F singular, A=B no escalar o sin conexión. No ampliar timeouts.
