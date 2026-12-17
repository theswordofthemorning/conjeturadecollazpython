/- En la inducción con H≥24, retirar las noventa clases y reservar
   el paso s+3 para las visitas que requieren un plazo mayor. -/
import ClasesTercero
namespace InduccionTercero
open Salidas TresUnos RachaDerecha RaicesGrafo InduccionAisladas InduccionTresClases
open FechasDerecha DosTrasRacha FamiliasSalida MetasSalida InduccionRacha FalloMenor
open CuatroPares UmbralTercero ClasesTercero InduccionSalida

def Posterior (k H A s F i : Nat) :=
    if i=s+3 then
      (F%8=5 ∨ F%8=7) ∧ ∃ j, 24<j ∧ j≤H ∧ 2*s+7≤j ∧ s+20≤j ∧ Nueva k A s j
    else Prueba k H A s F i

def RevisarTres (k H s F : Nat) := ∃ A i, Sitio k A ∧ i≤H ∧ Fecha k H s i ∧
    iterar i (81*k+20)%3=2 ∧ Posterior k H A s F i

theorem cubiertas {k s F H : Nat} (g : 0<k) (e : Rama k s F) (h : 24≤H)
    (p : Visita k clases) : Revisar k H s := by
  obtain ⟨A,j,w,b⟩ := (proyectar g e).mp p
  have := (cotas g e w).2.1
  exact ⟨A,s+3,w.1,by omega,Or.inr (Or.inl (by omega)),destino w,j,by omega,w.2.1⟩

theorem prueba {k H s F A i : Nat} (g : 0<k) (e : Rama k s F)
    (r : k%32≠19) (n : ¬Visita k clases) (a : Sitio k A)
    (q : LlegaEn k H A i) (f : ∀ m, m<i → ¬LlegaEn k H A m) :
    Posterior k H A s F i := by
  unfold Posterior
  split
  · next eq =>
      subst i
      obtain ⟨j,t,y⟩ := q
      have w : Nueva k A s j := ⟨a,y,fun _ h => f (s+2) (by omega) ⟨j-1,by omega,h⟩⟩
      have l : 24<j := Nat.lt_of_not_ge fun b => n ((proyectar g e).mpr ⟨A,j,w,b⟩)
      obtain ⟨c,d,_⟩ := cotas g e w
      obtain ⟨_,_,b,_⟩ := cuatro e w
      unfold Caso at b
      exact ⟨by omega,j,l,t,c,d,w⟩
  unfold Prueba
  split
  · next eq =>
      subst i
      obtain ⟨j,t,y⟩ := q
      have w : Otro k A s j := ⟨a,y,fun _ h => f (s+1) (by omega) ⟨j-1,by omega,h⟩⟩
      have h : 0<j := by
        cases j with
        | zero => exact False.elim (r (directo g e w).2.2.1)
        | succ j => omega
      refine ⟨j,t,umbrales g e w h,?_⟩
      by_cases u : j≤24
      · exact Or.inl ⟨u,(equivale g e r u).mp w⟩
      exact Or.inr ⟨by omega,w⟩
  exact q

theorem revisar {k s F H : Nat} (g : 0<k) (e : Rama k s F) (r : k%32≠19)
    (n : ¬Visita k clases) : Revisar k H s ↔ RevisarTres k H s F := by
  constructor
  · rintro ⟨A,i,a,l,_,_,p⟩
    obtain ⟨m,b,q,f⟩ := minimo (P:=LlegaEn k H A) p
    exact ⟨A,m,a,by omega,fecha g (racha e) a q f,residuo a q f,prueba g e r n a q f⟩
  rintro ⟨A,i,a,l,y,b,p⟩
  unfold Posterior at p
  split at p
  · next eq =>
      subst i
      obtain ⟨_,j,_,t,_,_,w⟩ := p
      exact ⟨A,_,a,l,y,b,j,t,w.2.1⟩
  exact (InduccionSalida.buscar g e r).mpr ⟨A,i,a,l,y,b,p⟩

def Falta (k H s F : Nat) :=
    k%27≠12 → k%32≠19 → ¬Visita k clases → Apoyo k H (9*k+2) →
    ¬RevisarTres k H s F → ¬Corte k H → Bien k

theorem conservar {k s F H : Nat} (g : 0<k) (e : Rama k s F) (h : 24≤H) :
    Obligacion k H s ↔ Falta k H s F := by
  constructor
  · intro p z r n a t
    exact p z a (fun q => t ((revisar g e r n).mp q))
  intro p z a t
  have r : k%32≠19 := fun l => t (sin_consulta g e l (by omega))
  have n : ¬Visita k clases := fun l => t (cubiertas g e h l)
  exact p z r n a (fun q => t ((revisar g e r n).mpr q))

theorem reduccion : UnaClase.Todas ↔ ∀ k, 0<k → ∀ s F, Rama k s F →
    Falta k (plazo k) s F ∧ (Candidato k → Izquierda k (plazo k)) := by
  have p (k : Nat) : 24≤plazo k := by
    unfold plazo altura
    have := Nat.le_max_left 20 k.log2
    omega
  rw [InduccionRacha.reduccion]
  constructor
  · intro u k g s F e
    have w := u k g s (racha e)
    exact ⟨(conservar g e (p k)).mp w.1,w.2⟩
  rintro u k g s ⟨v,h,o⟩
  have e : Rama k s (3^s*v) := ⟨v,h,o,rfl⟩
  have w := u k g s _ e
  exact ⟨(conservar g e (p k)).mpr w.1,w.2⟩

#print axioms cubiertas
#print axioms revisar
#print axioms conservar
#print axioms reduccion
end InduccionTercero
