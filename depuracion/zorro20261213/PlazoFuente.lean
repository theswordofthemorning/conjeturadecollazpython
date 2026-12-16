/- Todas las excepciones del plazo propio son también excepciones
   en la red. Las cuatro menores se verifican por sobreaproximación. -/
import BordeFuente
namespace PlazoFuente
open Salidas TerminalesHuella RelojFuente ComponenteTerminal IndiceTerminal
open InduccionImpares VecinasPrefijo FuenteTerminal MaximoFuente TechoFuente

def Activas (h : Nat) := ∀ s l n, Indice s l → Fuente n s → codigo l/2<2^(h+1) →
  Usado (2^(h+1)) (6*h/5) (24*n+17)

def libre (c : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f+1, a => a<c || (a>c && libre c f (a/2) &&
      (a%4!=1 || libre c f ((3*a+1)/4)) &&
      (a%3!=2 || libre c f ((2*a-1)/3)))

theorem correcto {a c f : Nat} (u : 0<a) (p : libre c f a=true) : ¬Ruta a c := by
  induction f generalizing a with
  | zero => simp [libre] at p
  | succ f ih =>
    intro r
    have := limite u r
    simp only [libre,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at p
    rcases p with w|⟨⟨⟨g,x⟩,y⟩,z⟩
    · omega
    obtain ⟨j,q⟩ := r
    cases q with
    | fin => omega
    | @paso _ b _ _ l t =>
      refine ih (menor u l).1 ?_ ⟨_,t⟩
      unfold Baja at l
      rcases l with ⟨_,rfl⟩|⟨_,_,_⟩|⟨_,_⟩|⟨_,_,rfl,_⟩
      · exact x
      · rw [show b=(3*a+1)/4 by omega]
        exact y.resolve_left (by omega)
      · rw [show b=(2*a-1)/3 by omega]
        exact z.resolve_left (by omega)
      exact x

def comprobar (h c : Nat) :=
  (List.range (2^(h+1))).all fun k =>
    (List.range (6*h/5+1)).all fun i =>
      libre c 8 (iterar i (9*k+2)) && libre c 8 (iterar i (81*k+20))

theorem control {h c : Nat} (p : comprobar h c=true) : ¬Usado (2^(h+1)) (6*h/5) c := by
  rintro ⟨x,i,⟨k,b,g⟩,a,r⟩
  have q := List.all_eq_true.mp (List.all_eq_true.mp p k (List.mem_range.mpr b))
    i (List.mem_range.mpr (by omega))
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp q
  rcases g with rfl|rfl
  · exact correcto (positivo (by omega) i) u r
  exact correcto (positivo (by omega) i) v r

theorem falla {h l n s d : Nat} (g : codigo l/2<2^(h+1)) (m : 1<s)
    (a : s=3*l ∨ s=6*l+1) (r : Reloj s n d)
    (z : ¬Usado (2^(h+1)) (6*h/5) (24*n+17)) : ¬Activas h := by
  obtain ⟨v,p,o,e⟩ := r
  have f : FinImpar s (36*n+27) := ⟨d+2,v,p,o,e⟩
  rw [Nat.pow_add,Nat.mul_comm (2^d),Nat.mul_assoc] at p
  have t : Terminal s := (clase (by omega)).mpr (Or.inr ⟨by omega,_,f,by omega⟩)
  obtain ⟨j,q⟩ := corresponde (by omega) t (by omega)
  have := TerminalesHuella.unico (FuenteTerminal.valor q).1 f
  rw [show j=n by omega] at q
  exact fun b => z (b s l n ⟨by omega,t,a⟩ q g)

theorem criterio (h : Nat) : Activas h ↔ maximo h≤6*h/5 := by
  refine ⟨fun u => ?_,fun b _ _ _ q p g => activa q p g b⟩
  rw [plazo]
  suffices (h=0 ∨ h=1 ∨ h=2 ∨ h=4 ∨ h=11 ∨ h=12) → False by
    exact ⟨fun p => this (by omega),fun p => this (by omega),fun p => this (by omega),
      fun p => this (by omega),fun p => this (by omega),fun p => this (by omega)⟩
  rintro (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact falla (l:=1) (s:=7) (n:=0) (d:=1) (by decide) (by decide) (by decide)
      ⟨1,by decide,by decide,by decide⟩ (control (by decide +kernel)) u
  · exact falla (l:=29) (s:=175) (n:=24) (d:=2) (by decide) (by decide) (by decide)
      ⟨11,by decide,by decide,by decide⟩ (control (by decide +kernel)) u
  · exact falla (l:=5) (s:=31) (n:=6) (d:=3) (by decide) (by decide) (by decide)
      ⟨1,by decide,by decide,by decide⟩ (control (by decide +kernel)) u
  · exact falla (l:=21) (s:=127) (n:=60) (d:=5) (by decide) (by decide) (by decide)
      ⟨1,by decide,by decide,by decide⟩ (control (by decide +kernel)) u
  · exact falla (l:=21845) (s:=131071) (n:=3587226) (d:=15) (by decide) (by decide)
      (by decide) ⟨1,by decide,by decide,by decide⟩ BordeFuente.once u
  exact falla (l:=21845) (s:=131071) (n:=3587226) (d:=15) (by decide) (by decide)
    (by decide) ⟨1,by decide,by decide,by decide⟩ BordeFuente.doce u

#print axioms correcto
#print axioms control
#print axioms falla
#print axioms criterio
end PlazoFuente
