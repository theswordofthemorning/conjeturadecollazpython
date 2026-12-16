/- La clase 12 módulo 16 desaparece ya en cuatro pasos de partida.
   En el resto se heredan los filtros de las visitas ordinarias. -/
import InduccionVecinas
namespace PlazoVecinas
open Salidas RaicesGrafo HuellaPrefijo VecinasPrefijo InduccionVecinas
open InduccionTresClases FalloMenor ClasesTercero

theorem cuatro {k H : Nat} (e : k%16=12) (h : 4≤H) : Completa k H := by
  let t := k/16
  have v : k=16*t+12 := by unfold t; omega
  have a : iterar 2 (9*k+2)=108*t+83 := by
    change T (T (9*k+2))=_
    unfold T; split <;> split <;> omega
  have b : iterar 4 (81*k+20)=81*t+62 := by
    change T (T (T (T (81*k+20))))=_
    unfold T; repeat' first | omega | split
  apply Or.inl
  constructor
  · exact ⟨12*t+9,108*t+83,by omega,Or.inl (by omega),_,
      ⟨2,by omega,base _⟩,0,by omega,by rw [a]; exact base _⟩
  have p : Baja (81*t+62) (54*t+41) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  obtain ⟨w,q,r,s⟩ := HuellaPrefijo.anterior (z:=54*t+41) (by omega)
  exact ⟨w/9,w,by omega,Or.inl (by omega),w,
    ⟨4,h,by rw [b]; exact bajar p q⟩,0,Nat.zero_le _,base _⟩

def Derecha (k H : Nat) :=
    k%27≠12 → k%32≠19 → ¬Visita k clases →
    Apoyada k H (9*k+2) → ¬Apoyada k H (81*k+20) →
    ¬Cruce H (9*k+2) (81*k+20) → Bien k

def Izquierda (k H : Nat) :=
    (¬Apoyada k H (9*k+2) → ¬Cruce H (9*k+2) (81*k+20) → Bien k) ∧
    (Doble k H → InduccionAisladas.Auxilio k)

theorem separar {k H : Nat} (g : 0<k) (t : plazo k≤H) :
    Deber k H ↔ (k%16≠12 → Derecha k H ∧ (Candidato k → Izquierda k H)) := by
  constructor
  · intro a _
    exact ⟨fun _ _ _ _ v d => a.1 d (Or.inr v),
      fun _ => ⟨fun v d => a.1 d (Or.inl v),a.2⟩⟩
  have h : 24≤H := by
    unfold plazo altura at t
    have := Nat.le_max_left 20 k.log2
    omega
  intro u
  by_cases b : k=39768215
  · subst k; exact necesaria resuelta
  by_cases e : k%16=12
  · exact cubierta (cuatro e (by omega))
  obtain ⟨d,i⟩ := u e
  have criba (a : ¬Apoyada k H (9*k+2)) : Izquierda k H :=
    i (filtrar g b t (fun c => a (incluye (.inl rfl) (.inl c))))
  constructor
  · intro n f
    by_cases a : Apoyada k H (9*k+2)
    · have w := f.resolve_left (fun z => z a)
      obtain ⟨s,v,l,o⟩ := RachaVisitante.factor (a:=81*k+21) (by omega)
      have r : DosTrasRacha.Rama k s (3^s*v) := ⟨v,l,o,rfl⟩
      have j : ¬FechasDerecha.Revisar k H s := by
        intro y
        rcases (InduccionRacha.salida g (InduccionSalida.racha r)).mpr (Or.inl y) with p|p
        · exact w (incluye (.inr rfl) p)
        exact n (directos p)
      exact d (fun z => w (incluye (.inr rfl) (InduccionRacha.doce (by omega) z)))
        (fun z => j (InduccionSalida.sin_consulta g r z (by omega)))
        (fun z => j (InduccionTercero.cubiertas g r h z)) a w n
    exact (criba a).1 a n
  intro w
  exact (criba w.1).2 w

theorem reduccion : UnaClase.Todas ↔ ∀ k, 0<k → k%16≠12 →
    Derecha k (plazo k) ∧ (Candidato k → Izquierda k (plazo k)) := by
  rw [InduccionVecinas.reduccion plazo]
  constructor
  · exact fun a k g => (separar g (Nat.le_refl _)).mp (a k)
  intro a k
  by_cases e : k=0
  · subst k
    exact necesaria ⟨⟨1,by decide⟩,⟨6,by decide⟩⟩
  exact (separar (by omega) (Nat.le_refl _)).mpr (a k (by omega))

#print axioms cuatro
#print axioms separar
#print axioms reduccion
end PlazoVecinas
