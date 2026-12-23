import CodexBBordeV
import CodexBDesfasesAcotados

/- Codex B · Si z escapa, el margen fijo de fechas y pesos sólo
   deja una lista finita, acotada en ambos sentidos. Se usa
   la cota global de Fase 4 en un récord posterior del mismo z. -/
namespace CodexBBandaFuga
set_option exponentiation.threshold 640
open Salidas Reinicios CodexBEntrada CodexBCapasV CodexBArbolCima
open CodexBPrimerExceso CodexBDesfasesAcotados
variable {z x e d B : ℕ}

theorem posterior (v : 0<z) (p : ¬Repite z) (d : ℕ) :
    ∃ b k, Llega b (d+k) z := by
  obtain ⟨b,u,t⟩ := altas v p (2^d*z)
  obtain ⟨i,h⟩ := hasta (zona (conserva v t))
  have a : d ≤ i := by
    by_contra! g
    have f := (CodexBReservaCaja.cota z i).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) g.le)).trans u)
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  exact ⟨b,k,h⟩

theorem limite (h : Llega B e z) (g : iterar d x=iterar e z) :
    3^peso d x*x*2^e≤3^peso e z*(2^620*z)*2^d := by
  have q := BasesPadres.cota d x
  rw [g,h.1] at q
  apply (Nat.mul_le_mul_right (2^e) q).trans
  rw [show 2^d*(B+1)*2^e=2^e*(B+1)*2^d by ring]
  exact Nat.mul_le_mul_right _ (CodexBAlturaPrecio.cota h)

theorem cociente (v : 0<z) (p : ¬Repite z) (g : iterar d x=iterar e z) :
    3^peso d x*x*2^e≤3^peso e z*(2^620*z)*2^d := by
  obtain ⟨b,k,h⟩ := posterior v p e
  have a : iterar (d+k) x=iterar (e+k) z := by rw [sumar,sumar,g]
  have t := limite h a
  rw [Cota.sumaPeso,Cota.sumaPeso,g,pow_add,pow_add,pow_add,pow_add] at t
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<3^peso k (iterar e z)*2^k)
  calc
    _ = 3^peso d x*3^peso k (iterar e z)*x*(2^e*2^k) := by ring
    _ ≤ _ := t
    _ = _ := by ring

def margen (B : ℕ) := 2^620*6^B

theorem techo (v : 0<z) (p : ¬Repite z) (g : iterar d x=iterar e z)
    (a : d≤e+B) (b : peso e z≤peso d x+B) : x≤margen B*z := by
  have t := cociente v p g
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^peso d x*2^e)
  calc
    _ = 3^peso d x*x*2^e := by ring
    _ ≤ _ := t
    _ ≤ 3^(peso d x+B)*(2^620*z)*2^(e+B) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b))
        (Nat.pow_le_pow_right (by decide) a)
    _ = _ := by
      rw [pow_add,pow_add,margen,show (6:ℕ)=3*2 by decide,mul_pow]
      ring

theorem dos (v : 0<z) (p : ¬Repite z) (h : Acotado z B x) :
    x≤margen B*z ∧ z≤margen B*x := by
  obtain ⟨d,e,g,a,b,c,f⟩ := h
  have q := (CodexBIdentidad.shortcut x z).mpr ⟨d,e,g⟩
  have u : 0<x := by
    by_contra! l
    have r : Repite 0 := ⟨0,0,rfl⟩
    exact p ((clase q).mp (by rwa [Nat.eq_zero_of_le_zero l]))
  exact ⟨techo v p g a f,techo u (mt (clase q).mp p) g.symm b c⟩

theorem finitos (v : 0<z) (p : ¬Repite z) (B : ℕ) :
    {x | Acotado z B x}.Finite :=
  (Set.finite_Iic (margen B*z)).subset fun _ h=>(dos v p h).1

theorem precio_igual (v : 0<z) (p : ¬Repite z) (h : Pareja z x) : x≤2^620*z := by
  obtain ⟨d,g,t⟩ := h
  simpa only [margen,pow_zero,mul_one] using
    techo (B:=0) v p g (by omega) (by omega)

end CodexBBandaFuga
#print axioms CodexBBandaFuga.cociente
#print axioms CodexBBandaFuga.dos
#print axioms CodexBBandaFuga.finitos
#print axioms CodexBBandaFuga.precio_igual
