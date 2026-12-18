# Estado para continuar — 18-12-2026

[Premisa](PREMISA_DE_INVESTIGACION.md) · Collatz sin asumirla.

## Fase actual

**[Prioridad de fase 3](FASE_3_EL_ZORRO_DE_3_COLLATZ.md#prioridad-de-la-fase-3)**. Quedan 6800 de 589824 padres. Para pasar a 6799, dar a cada P(t)=212383+589824t, t≥0, un positivo menor que comparta su órbita. Exigir encuentro con [la base](depuracion/zorro20261213/IDENTIDAD_BASE.md) para todos equivaldría a Collatz. [Método](depuracion/zorro20261213/TANDAS.md#comparar-padres) · [Balance del 18](depuracion/zorro20261213/RECORRIDO.md#balance-del-18-de-diciembre) · [Piloto](depuracion/zorro20261213/DIEZ_PADRES.md).

**[Victus3](depuracion/zorro20261213/victus3_20261218/INFORME.md).** [G59](depuracion/zorro20261213/victus3_20261218/MASA_G59.md) retira el piloto ⇔ máximo pendiente o(N). Falta anular la masa de mínimos reales descontando [grupos transitorios](depuracion/zorro20261213/victus3_20261218/LEY_GRUPOS.md). [Controles](depuracion/zorro20261213/victus3_20261218/CONTROL_ALTURAS.md) · [Alturas](depuracion/zorro20261213/victus3_20261218/ALTURAS.md) · [Permanencia](depuracion/zorro20261213/victus3_20261218/PERMANENCIA.md) · [Ciclos y fugas](depuracion/zorro20261213/victus3_20261218/DESFASE_IMPAR.md). [Victus2](depuracion/zorro20261213/victus2_20261218/INFORME.md) verifica descenso bajo 2⁵⁶⁵ en más del 99,901 %.

**[Piloto](depuracion/zorro20261213/victus3_20261218/CIFRAS.md).** Mejor de diez a plazo 30. [Cuatro reglas](depuracion/zorro20261213/victus3_20261218/SIETE.md) en 628 padres. Con 24 cifras en 16, 14 en 30 y seis impares inversos hasta 8192 queda 1,94008805·10⁻¹²⁸ de P.

**[Adelanto](depuracion/zorro20261213/victus3_20261218/ADELANTO_IMPAR.md).** Clasificados los 108800 pares padre y sitio inicial. [Siete fórmulas](depuracion/zorro20261213/victus3_20261218/FORMULAS_CUATRO.md) en 262 padres. Fuera de dos impares adicionales, [cuatro](depuracion/zorro20261213/victus3_20261218/REDONDEO_CUATRO.md) sólo cubren t≡4 módulo 9 en P hasta 116. [Pausa y verificaciones](depuracion/zorro20261213/victus3_20261218/PAUSA.md). [Serie de seis](depuracion/zorro20261213/victus3_20261218/RACHA_SEIS.md) comprobada. Queda verificar el recuento lateral en 8192.

## Otras rutas de fase 3

[Recorrido del 17](depuracion/zorro20261213/RECORRIDO.md#balance-del-17-de-diciembre) · [Tres preguntas](FASE_3_EL_ZORRO_DE_3_COLLATZ.md#tres-preguntas-para-cada-tanda) · [Control de antecedentes](depuracion/zorro20261213/CONTROL_LITERATURA.md).

**[Vecinos](depuracion/zorro20261213/VECINAS_LAZO.md).** Collatz ⇔ 4q−2∼4q−1 con relojes libres para q≡19 mod 24. [Frontera](depuracion/zorro20261213/TECHO_LAZO.md) · [Sincronía](depuracion/zorro20261213/DOBLE_LAZO.md) · [Control](depuracion/zorro20261213/evidencia_vecinas_lazo.txt).

[Principia](depuracion/zorro20261213/MAPA_PRINCIPIA.md) compara u,9u+1 (u=9t+7). [Criterio por etiquetas](depuracion/zorro20261213/PUENTE_PRINCIPIA.md) en [Lean](depuracion/zorro20261213/evidencia_lean_principia.txt). Preimágenes conjuntas prescritas abiertas.

**[Frontera](depuracion/zorro20261213/COLA_LAZOS.md).** Si x↛1, ≥cₓY^s separaciones permanentes en una subsucesión de bandas. [s=3/4](depuracion/zorro20261213/SEMILLAS_LAZO.md), [s=0,9100003, nivel 20](depuracion/zorro20261213/TABLAS_CONOS.md). [Control](depuracion/zorro20261213/evidencia_cola_lazos.txt). Objetivo por [bloques ×32](depuracion/zorro20261213/COLA_LAZOS.md#objetivo-por-bloques-de-razón-32), Uₙ₊₁≤23Uₙ+C·22ⁿ.

**[Ciclos](depuracion/zorro20261213/CICLO_TECHO.md).** Revisar máximo impar <2·mínimo. [Cierres](depuracion/zorro20261213/CIERRE_TECHO.md) ↔ ciclos no triviales ([máximos 20 mod 27](depuracion/zorro20261213/MAXIMO_CICLO.md)).

**[Conexión](depuracion/zorro20261213/RED_FINITA.md).** [B(M)=M^β/(log M)^(3/2)](depuracion/zorro20261213/LONGITUD_PREFIJOS.md), β=H₂(log₃ 2). O(B) pasos y [M/24+O(B/log M) componentes](depuracion/zorro20261213/SUMA_PERIODOS.md).

**[Emparejamiento](depuracion/zorro20261213/EMPAREJAR_FUENTE.md).** [Circuitos y cadena](depuracion/zorro20261213/CADENA_TECHO.md). [Rayo](depuracion/zorro20261213/RAYO_FUENTE.md) ⇔ divergencia.

**[Preprint del 17](https://doi.org/10.5281/zenodo.25330581)** · [Verificación](papers/fase3_20261217/LEEME.md). [H(m)<2m](depuracion/zorro20261213/PRECIO_MITAD.md), [ley por rotaciones](depuracion/zorro20261213/GIROS_MITAD.md) y [error uniforme](depuracion/zorro20261213/MARGEN_GIRO.md). Lean local.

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
- **Garner/Wu.** [Alpacas](depuracion/garner20260926/Alpacas.md). Wu 2 probado. [Wu 1](depuracion/gao20260920/formal/WuEnunciado.lean) equivale a convergencia en densidad 1. [Altura](depuracion/gao20260920/formal/AlturaT.lean). Pendiente [impreso](papers/revision20260927/cnki_wu_20261017.md).
- **Ocelotas.** [Cruce 13 132](depuracion/cst20260930/PLAZO_UNIFORME.md) en Lean desde 2. 301 993 local, 10 439 860 590 externo. [83 rachas](depuracion/cst20260930/revision_rozier_20261016/REVISION.md) requiere LMN o Rhin y cobertura externa.
- **Perdices.** [Colisiones](depuracion/perdices20261007/COLISIONES.md) da recíprocos sumables y producto divergente en órbitas positivas inyectivas. [Mínimos](depuracion/perdices20261007/MINIMOS.md) reduce Collatz a MuroB y ausencia de ciclos no triviales. [Condiciones de reapertura](depuracion/balance20261025/BALANCE.md#condiciones-para-reabrir-la-búsqueda).

## Frentes abiertos

[Clases fantasma](depuracion/raton20261212/LECTURA_INTERNA.md) y [test tras la salida](depuracion/raton20261212/PRUEBA_POR_FASES.md) para −1, −5 y −17.

Perdices. [Mezcla excepcional](depuracion/perdices20261025/FRECUENCIAS_TEMPORALES.md), [reloj P](depuracion/perdices20261007/congruencias_codex20261016/RUTA_CODEX.md), [concatenaciones](depuracion/perdices20261007/COMPLEJIDAD.md) y [matrices](depuracion/perdices20261026/CONSTANTES_F_INVERTIBLE.md). [Balance ternario](depuracion/perdices20261025/OBSERVABILIDAD_TERNARIA.md) y 1391 [ventanas](depuracion/perdices20261007/congruencias_codex20261016/VENTANAS_SIMULTANEAS.md) admiten 23.

[Judas/J2](depuracion/judas20261016/J2_MECANISMOS.md), [YAH](depuracion/judas20261016/escalera/yah/INFORME_YAH.md) y [Nashida](depuracion/ccchallenge20261019/NASHIDA_ANALIZAR.md) siguen abiertos. Riemann/Alpöge. El [reloj modular](depuracion/exploracionriemann20261122/RETORNOS_CON_TRES_DIVISORES.md) fuerza tres divisores. [Compresión](depuracion/exploracionriemann20261122/COMPRESION_POR_ESCALAS.md) deja ≤238X^(19/20) [alturas excepcionales](depuracion/exploracionriemann20261122/UMBRALES_PUROS.md).

## Revisión y publicación

[Pendientes](gaopendientes.md) · [prioridad](papers/revision20260927/REVISION.md) y [Rozier](depuracion/cst20260930/revision_rozier_20261016/PLAN_RESPUESTA.md). [Manuscritos I–III](papers/README.md) y [expediente JAR](papers/jar/LEEME.md). [IV en Zenodo](https://doi.org/10.5281/zenodo.25028197). [Qeios](papers/qeios/LEEME.md) retirado. [Palomar](papers/palomar/LEEME.md) verifica Gao. [Minería y depósitos](mineria.md).

## Evidencia y conservación

[Mapa](depuracion/mapa20261011/MapaDependenciasComplex.html) · [559 piezas y 1295 relaciones](depuracion/mapa20261011/auditoria_mapa.json). [2893 afirmaciones](depuracion/coherencia20260913/registro.json) (2236 demostradas, 634 medidas, 13 conjeturadas, diez refutadas). [SQLite](depuracion/zorro20261213/VARIACIONES.md) con 329 series, 9191 variaciones, 6941 cruces A/B/C/D.

[Balance](depuracion/balance20261025/evidencia.json), [Ocelotas](depuracion/cst20260930/evidencia_rozier.json), [Perdices](depuracion/perdices20261007/congruencias_codex20261016/evidencia_sesion.json) y [altas anteriores](depuracion/revision20261210/evidencia_registro_cigarras.json). Dos huellas pendientes en [Casa](depuracion/casa20261005_recuperada/RECUPERACION.md) y [conciliación](depuracion/jinetas20261010/CONCILIACION.md).

[Perdices](depuracion/perdices20261026/AUDITORIA_RUTA.md) sin agotamiento. Retomar con F singular, A=B no escalar o sin conexión. No ampliar timeouts.
