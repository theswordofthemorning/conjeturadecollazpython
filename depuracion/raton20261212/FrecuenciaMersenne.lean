/- Sólo se pide una desigualdad de pesos en los exponentes aún abiertos. -/
import FrecuenciaRama

namespace FrecuenciaRama
open Copa Salidas PruebaM NucleoPositivo PlazoRama PodaM

def EnsayoM := ∀ n, 13≤n → FaltaM n → Pendiente (A n) →
    Margen (729*M (A n)) (M (A n))

theorem de_menor {a : Nat} (ha : 39≤a) (ho : a%2=1) (h : EnsayoM)
    (hp : Pendiente a) (hl : Llega (M (a-14))) : Llega (M a) := by
  have hh : Junta (729*M a) (M (a-14)) := ⟨38,24,desplazar (by omega)⟩
  have hy := (mismo_fin hh).mpr hl
  let n := (a-13)/2
  have he : A n=a := by unfold A n; omega
  have hn : 13≤n := by unfold n; omega
  have hu : 0<M a := by
    have := Nat.lt_two_pow_self (n:=a)
    unfold M
    omega
  by_cases hs : Exito n.log2 7 (SieteRelojes.destino 0 n)
  · have hx : Junta (M (A n)) (729*M (A n)) := Cita.junta (basta hn hs)
    rw [he] at hx
    exact (mismo_fin hx).mpr hy
  have hv := h n hn hs (by rwa [he])
  rw [he] at hv
  exact transferir hy hu hv

theorem frecuencia_mersenne : Mersenne ↔ EnsayoM := by
  constructor
  · intro h n hn _ _
    have hh := h (A n) (by unfold A; omega)
    have hu := NucleoPositivo.mersenne.mp h (A n) (by unfold A; omega) (by unfold A; omega)
    exact (dos ((mismo_fin hu).mp hh) hh).ida
  intro h a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    by_cases h0 : a<36
    · exact (salida a).mpr (inicial ha h0)
    by_cases he : a%2=0
    · have hg := impares_solo ((a-2)/2)
      rw [show 2*((a-2)/2)+1=a-1 by omega,show 2*((a-2)/2)+2=a by omega] at hg
      exact (mismo_fin hg).mp (ih _ (by omega) (by omega))
    by_cases h1 : a=37
    · rw [h1]
      exact ⟨340,by decide +kernel⟩
    by_cases hc : Cubierto (a+1)
    · obtain ⟨c,hp,hl,hj⟩ := primera_bajada (by omega) hc
      exact (mismo_fin hj).mpr (ih c hl hp)
    by_cases hu : (a-35)/2%2048=627
    · exact (mismo_fin (segunda_bajada (by omega) (by omega) hu)).mpr
        (ih _ (by omega) (by omega))
    have h2 := ih (a-14) (by omega) (by omega)
    by_cases hd : Debuta a
    · have hv : Junta (M a) (729*M a) :=
        ⟨a+33,a+33,(exacto (by omega) (by omega) (by omega) (by omega)).mpr ⟨rfl,rfl,hd⟩⟩
      have hg : Junta (729*M a) (M (a-14)) := ⟨38,24,desplazar (by omega)⟩
      exact (mismo_fin (TresUnos.trans hv hg)).mpr h2
    exact de_menor (by omega) (by omega) h ⟨by omega,by omega,hc,hu,hd⟩ h2

#print axioms frecuencia_mersenne
end FrecuenciaRama
