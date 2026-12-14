/- El exponente de la identidad t ∼ 3^a t+1, para 3 ∤ t. -/
import DosRaices

namespace DosRaices
open Salidas Copa TresUnos SieteRelojes SaltoTrece

def Ley (a : Nat) := ∀ t, t%3≠0 → Junta t (V 1 a t)

theorem subir {a : Nat} (h : Ley a) : Ley (a+1) := by
  intro t ht
  have hu := h (4*t) (by omega)
  rw [show 4*t=2*(2*t) by omega] at hu
  have hv := trans (impar a (2*t)) (mitad (a+1) t)
  exact trans (vuelta (show Junta (2*(2*t)) t from ⟨2,0,by
    rw [show 2*(2*t)=2^2*t by omega]
    exact dobles _ _⟩)) (trans hu hv)

theorem extender {a p : Nat} (h : Ley a) (hp : a≤p) : Ley p := by
  induction p with
  | zero => rwa [show a=0 by omega] at h
  | succ p ih =>
    by_cases he : a=p+1
    · rwa [he] at h
    exact subir (ih (by omega))

theorem segundo {a p : Nat} (h : Ley a) (hp : a<p) {t : Nat} (ht : t%3≠0) :
    Junta t (V 2 p t) := by
  have hi := impar (p-1) t
  rw [Nat.sub_add_cancel (by omega : 1≤p)] at hi
  exact trans (vuelta (show Junta (2*t) t from ⟨1,0,dobles 1 _⟩))
    (trans (extender h (by omega : a≤p-1) (2*t) (by omega)) hi)

theorem factor (t : Nat) (ht : 0<t) : ∃ i u, t=3^i*u ∧ u%3≠0 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hu : t%3=0
    · obtain ⟨i,u,hv,hq⟩ := ih (t/3) (by omega) (by omega)
      refine ⟨i+1,u,?_,hq⟩
      rw [Nat.pow_succ',Nat.mul_assoc,←hv]
      omega
    exact ⟨0,t,by simp,hu⟩

theorem unir {a p q : Nat} (h : Ley a) (hp : a≤p) (hq : a≤q)
    (t : Nat) : Junta (V 1 p t) (V 1 q t) := by
  cases t with
  | zero => exact ⟨0,0,by simp [iterar,V]⟩
  | succ t =>
    obtain ⟨i,u,he,hu⟩ := factor (t+1) (by omega)
    rw [he,mover,mover]
    exact trans (vuelta (extender h (by omega : a≤p+i) _ hu))
      (extender h (by omega : a≤q+i) _ hu)

theorem mixto {a p q : Nat} (h : Ley a) (hp : a<p) (hq : a≤q)
    (t : Nat) : Junta (V 2 p t) (V 1 q t) := by
  cases t with
  | zero => exact ⟨1,0,by simp [iterar,V]; decide⟩
  | succ t =>
    obtain ⟨i,u,he,hu⟩ := factor (t+1) (by omega)
    rw [he,mover,mover]
    exact trans (vuelta (segundo h (by omega : a<p+i) hu))
      (extender h (by omega : a≤q+i) _ hu)

theorem regresar {b l a p q : Nat} (hf : Fila b l a p q) {t : Nat}
    (hj : Junta (V a (p+5) t) (V 1 (q+5) t)) : Banda.Acierto (b+2^l*(3^5*t)) := by
  have ha := desplazar hf.2.1 (3^5*t)
  rw [Dirigir.destino_cero,mover] at ha
  have hb := desplazar (hf.2.2 ⟨0,by decide⟩) (3^5*t)
  rw [mover] at hb
  refine ⟨1,by decide,by decide,?_⟩
  apply (Alturas.tramo _ _).mpr hj
  · exact ⟨l,0,ha⟩
  · exact ⟨l,0,hb⟩

theorem dos_filas : Dos ↔ Doble := by
  refine ⟨doble,?_⟩
  intro h
  constructor
  · intro t
    exact regresar primera (uno h (by decide : 49≤54) t)
  · intro t
    exact regresar segunda (trans (vuelta (dos h (by decide : 50≤71) t))
      (uno h (by decide : 49≤70) t))

#print axioms dos_filas

theorem equivalencia : Ley 49 ↔ Preguntas := by
  constructor
  · intro h
    refine ⟨⟨fun t => regresar primera (unir h (by decide) (by decide) _),
      fun t => regresar segunda (mixto h (by decide) (by decide) _)⟩,?_⟩
    intro u hu
    have ha := desplazar (show Huella 0 126 1 2 65 by decide +kernel) u
    rw [Nat.zero_add] at ha
    refine ⟨1,by decide,by decide,?_⟩
    apply (Alturas.tramo (a:=u) (b:=V 2 65 u) _ _).mpr
    · exact segundo h (by decide) (by omega)
    · exact ⟨126,0,dobles 126 u⟩
    · exact ⟨126,0,ha⟩
  exact fun h _ ht => comun h ht

#print axioms equivalencia

theorem quitar_impar {a r u : Nat} (h : Ley a) (hr : a≤r+1)
    (hu : u%3≠0) (ho : u%2=1) : Junta (3^r*u) u := by
  have hp : (3^r*u)%2=1 := by rw [Nat.mul_mod,ho,Nat.pow_mod]; simp
  have he : Junta (3^r*u) (V 1 (r+1) u) := by
    unfold V
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact ⟨1,1,by
      simp only [iterar]
      unfold T
      rw [if_neg (by omega), if_pos (by omega)]⟩
  exact trans he (vuelta (extender h hr _ hu))

theorem quitar {a r t : Nat} (h : Ley a) (hr : a≤r+1) (ht : t%3≠0) :
    Junta (3^r*t) t := by
  obtain ⟨i,u,he,ho⟩ := descomponer t (by omega)
  have hu : u%3≠0 := by intro hz; rw [he,Nat.mul_mod,hz] at ht; simp at ht
  rw [he,Nat.mul_left_comm]
  exact trans (show Junta (2^i*(3^r*u)) (3^r*u) from ⟨i,0,dobles i _⟩)
    (trans (quitar_impar h hr hu ho) (vuelta (show Junta (2^i*u) u from ⟨i,0,dobles i _⟩)))

theorem descenso {a n : Nat} (h : Ley a) (hn : 1<n) (hd : a≤1) :
    ∃ m, 0<m ∧ m<n ∧ Junta n m := by
  by_cases hp : n%3=2
  · refine ⟨(2*n-1)/3,by omega,by omega,0,1,?_⟩
    rw [iterar,iterar,paso n (by omega)]
    rfl
  by_cases hz : n%3=0
  · obtain ⟨i,u,he,hu⟩ := factor n (by omega)
    have hi : 0<i := by
      cases i with
      | zero => simp at he; omega
      | succ => omega
    have hv := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 1≤3) hi)
    refine ⟨u,by omega,by omega,?_⟩
    rw [he]
    exact quitar h (by omega) hu
  obtain ⟨i,u,he,hu⟩ := factor (n-1) (by omega)
  have hi : 0<i := by
    cases i with
    | zero => simp at he; omega
    | succ => omega
  have hv := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 1≤3) hi)
  refine ⟨u,by omega,by omega,?_⟩
  rw [show n=V 1 i u by unfold V; omega]
  exact vuelta (extender h (by omega) _ hu)

theorem unidad : CotaRama.Ley ↔ Ley 1 := by
  constructor
  · intro h t ht
    exact CotaRama.comun (h _ (by omega)) (h _ (by unfold V; omega))
  intro h n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases he : n=1
    · exact ⟨0,he⟩
    obtain ⟨m,hm,hu,hv⟩ := descenso h (by omega : 1<n) (by decide)
    exact (mismo_fin hv).mpr (ih m hu hm)

theorem alto (h : Preguntas) {r t : Nat} (hr : 48≤r) (ht : t%3≠0) :
    Junta (3^r*t) t := quitar (equivalencia.mpr h) (by omega) ht

#print axioms alto
#print axioms unidad
end DosRaices
