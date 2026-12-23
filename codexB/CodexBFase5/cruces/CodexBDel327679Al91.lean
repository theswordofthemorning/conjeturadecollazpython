import CodexBCasillasElegidas

/- Codex B · Cruce explícito desde la columna de F4-135 del padre
   327679 hasta el padre 91. La cota de densidad se trata aparte. -/
namespace CodexBDel327679Al91
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (P Padre)
open CodexBDieciochoImpares (inicio)
open CodexBResiduoTrazo (avanza modulo)
open CodexBUltimoBrazo (V)
open CodexBGiroDeDosCasillas (razon razon_ley)
open CodexBProlongaLaAltura (altas rampa subida hereda)
open CodexBCasillasElegidas (Cruce entrega)
open CodexBPrecioDeLaRampa (grande)
set_option maxRecDepth 65000
set_option exponentiation.threshold 6000
set_option maxHeartbeats 7000000

def u : ℕ := 0x20d86de4c88a66e9a0f3166a140a463e514dea0bd0ff6f84745a41e0d4d93b0a43f78c3b1988d849064ea7bcb9de9c4d313bb9e01741e873e88a6354fdd734a2a5ad2e98afb28110edcb0356fec48e7a03f1540b01d28d3b45f709299f306837e10e03a332f96e28ef90a72d870f04f41b59569900a098d1d5573bee0386f2a2cecdac59797137662b93cd551ca5b56ff366a6e7ee6206f1f91f2865fa044476f8a120221249b9065b5317efe611779d703de493de2be3bb13ce233b70c2975cec685a6b869509138b84bc5016f06c722fbc3539555b09f2e6d0ab6391c705a633b968409c1acc64001be14e6334614c2b5c898282f29a6dd0a33650fd49daf61d2564a2ef245881f5ad9a3fce26015f56511d15ee7170765cbe19
def v : ℕ := 0x1f5816ce15af3e6423edb7b4c741ff89a014050af58521f68aea163b92a970f3f89bd32d8544b4452d94ff140bc3876ef7ff2d9de2516ff3dd760d615ddccf0fac22a01d2e4b7f0589237c780c6fb55b001d20c97c01c641a1f633e5947c46b8a9cc15d48c6242817b1ecf93728755de49061c9aab8b7601f63731498e4b230f4952c28e9f81d08a5a820fabfd10c27b4a4db2696c84eea2f4a4ffe30d514c9d3dee283acedd4180a54a7d2503271413df955e07f9ff355169c3b0c0257e80ab9f9bf80a3c052c69f6ba4cdcb0ad549e74ca9c3c5e4ce916e630f068818fe2fd902ee65cae9c47e3a091cc0b4e3f32b27a2ff6119c64f99f7b78e45ab77ed6dfceef5369b933a29251478cc956b9e2c73be4fcb38acb5fb67bfeb32a4a57200d94b90a4e6eef8c6184b69fc1b8df374d641b28f55fff0195aa3b1949e243f45fa553989c741c8dc1a6c8a363ba3ff218c469453730b2a088a5d946e3652384d7c37645a0d
def Y (n : ℕ) := P 327679 (3^371*(u+2^2265*n))
def X (n : ℕ) := P 91 (v+3^1800*n)

theorem datos : Padre 327679 ∧ Padre 91 ∧ peso 16 327679=16 ∧
    iterar 16 327679=215233604 := by
  unfold Padre
  decide +kernel
theorem restos : u<2^2265 ∧ v<3^1800 ∧
    3^1414*(215233604+3^389*u+1)=2^1414*(2^835*(3*(91+589824*v)+1)+1) := by
  decide +kernel
theorem intervalo : 93*2^2265<100*3^1429 ∧ 100*3^1429<96*2^2265 := by
  decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes u v
set_option maxRecDepth 5000
theorem cambio (n : ℕ) : Y n=327679+modulo 16 373*(u+2^2265*n) := by
  rw [Y,P,modulo,←mul_assoc 589824]
  rfl

theorem igualdad (n : ℕ) : rampa 16 1414 835 (Y n) (X n) := by
  rw [rampa,cambio,(avanza _ _ _ _).1,datos.2.2.1,datos.2.2.2,V,X,P]
  have e := restos.2.2
  have m : 3^1414*3^389*2^2265=2^1414*2^835*3*589824*3^1800 := by decide +kernel
  calc
    _ = 3^1414*(215233604+3^389*u+1)+3^1414*3^389*2^2265*n := by ring
    _ = _ := by rw [e,m];ring

theorem reserva (n : ℕ) : 2^1414∣iterar 16 (Y n)+1 :=
  (subida (igualdad n)).1

theorem precio : CodexBBandaDeDosCasillas.dentro (9/10) (99/100) (razon 16 16 1414 835) := by
  rw [razon_ley,show 16+1414=1429+1 by rfl,pow_succ]
  change CodexBBandaDeDosCasillas.dentro _ _ ((3:ℝ)^1429*3/(3*2^2265))
  have a : (93:ℝ)*2^2265<100*3^1429 := by exact_mod_cast intervalo.1
  have b : (100:ℝ)*3^1429<96*2^2265 := by exact_mod_cast intervalo.2
  unfold CodexBBandaDeDosCasillas.dentro
  constructor <;> field_simp <;> linarith

theorem todos (n : ℕ) : Cruce (9/10) (99/100) 16 1414 835 (Y n) (X n) := by
  have e : altas 16 327679 := by
    intro i v t
    simpa only [P,mul_zero,add_zero] using inicio (CodexBNudoDeV.dentro datos.1 0) v t
  refine entrega (by norm_num) (by norm_num) (by norm_num)
    (by rw [cambio];exact hereda e _ _) (igualdad n) (by rw [X,P];omega) ?_ ?_
  · have b : (327679:ℝ)≤Y n := by
      exact_mod_cast (show 327679≤Y n by rw [Y,P];omega)
    unfold grande
    linarith
  rw [cambio,(avanza _ _ _ _).2,datos.2.2.1]
  exact precio

end CodexBDel327679Al91
#print axioms CodexBDel327679Al91.datos
#print axioms CodexBDel327679Al91.restos
#print axioms CodexBDel327679Al91.reserva
#print axioms CodexBDel327679Al91.todos
