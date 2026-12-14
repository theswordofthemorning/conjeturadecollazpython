/- Todos los costes exactos, incluso con el origen coprimo con tres. -/
import AlcanzarCamaleonas

namespace Camaleonas
open CambiosFantasma TresUnos

def Admisible (q e k : Nat) :=
  (k=0 ∧ q+e=0) ∨
  (k=1 ∧ 0<q+e ∧ ∃ g ∈ fases, PuenteFases.peso (q+e) g=q) ∨
  (2≤k ∧ e≤3*k+extra q)

theorem guion (q e k : Nat) (h : Admisible q e k) : Cabe k q e := by
  rcases h with ⟨rfl,hz⟩|⟨rfl,_,g,hg,hw⟩|⟨hk,he⟩
  · exact ⟨[],by simp [Valida],by simp,by rw [show q=0 by omega]; rfl,by rw [hz]; rfl⟩
  · exact uno hg hw
  · exact construir hk he

theorem espectro (q e k : Nat) :
    (∃ x, 0<x ∧ x%3≠0 ∧ peso (q+e) x=q ∧ R (bits (q+e) x)=k) ↔
      Admisible q e k ∧ k≤techo q e := by
  constructor
  · rintro ⟨x,_,_,hq,hk⟩
    obtain ⟨hp,he⟩ := contar (q+e) x
    have hb := maximo (bits (q+e) x)
    rw [hk,hp,hq,show (bits (q+e) x).count false=e by omega] at hb
    refine ⟨?_,hb⟩
    obtain ⟨cs,hv,hl,hw⟩ := optimo (bits (q+e) x)
    rw [hk] at hl
    have hj := congrArg List.length hw
    rw [bits_largo,largo] at hj
    have hi : Imitacion x cs := (leer x cs).mpr (by rw [←hj,hw])
    have hc := peso_total hi
    rw [←hj,hq] at hc
    by_cases h : 2≤k
    · have hr := por_lista hv
      rw [←hj,←hc,hl] at hr
      exact .inr (.inr ⟨h,by omega⟩)
    cases cs with
    | nil =>
      rw [pasos] at hj
      exact .inl ⟨hl.symm,hj⟩
    | cons c cs =>
      cases cs with
      | cons d cs => simp only [List.length_cons] at hl; omega
      | nil =>
        obtain ⟨ha,hg⟩ := hv c (by simp)
        simp only [pasos,cuenta,Nat.add_zero] at hj hc
        exact .inr (.inl ⟨hl.symm,by omega,c.g,hg,by rw [hj,←hc]⟩)
  · rintro ⟨ha,hk⟩
    obtain ⟨cs,hv,hl,hc,hj⟩ := guion q e k ha
    obtain ⟨x,_,hu⟩ := realizar cs
    have hi : Imitacion x cs := by simpa using hu 0
    have hr := (precio (q+e) x k).mpr ⟨cs,hv,hl,hj,hi⟩
    have hq : peso (q+e) x=q := by rw [←hj,peso_total hi,hc]
    obtain ⟨w,hp,he,hw⟩ := testigo q e
    obtain ⟨ht,hf⟩ := contar (q+e) x
    have h : (bits (q+e) x).Perm w := by
      rw [List.perm_iff_count]
      intro b
      cases b <;> omega
    have := intervalo h hr (by omega)
    rwa [bits_largo,ht,hq] at this

set_option maxHeartbeats 800000 in
theorem ejemplo :
    R (bits 70 27)=17 ∧ peso 70 27=41 ∧
    ∀ k, (∃ x, 0<x ∧ x%3≠0 ∧ peso 70 x=41 ∧ R (bits 70 x)=k) ↔ 3≤k ∧ k≤31 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro k
  rw [espectro 41 29 k,Admisible,show techo 41 29=31 by decide,
      show extra 41=22 by decide]
  have hn : ¬∃ g ∈ fases, PuenteFases.peso (41+29) g=41 := by decide +kernel
  simp only [hn,and_false,false_or]
  omega

#print axioms espectro
#print axioms ejemplo
end Camaleonas
