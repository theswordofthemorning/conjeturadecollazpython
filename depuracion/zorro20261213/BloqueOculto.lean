/- La palabra 0100 seguida de r unos y 00 desde una visita a 20
   módulo 27 obliga un salto que no contiene ninguna otra visita. -/
import RachaOculta
namespace BloqueOculto
open Salidas RachaOculta FuenteTerminal EmparejarFuente
variable {z a b c u n k r i j y s t : Nat}

def Inicio (n u : Nat) := ∃ a b c, (27*n+20)%2=0 ∧
  a=T (27*n+20) ∧ a%2=1 ∧ b=T a ∧ b%2=0 ∧ c=T b ∧ c%2=0 ∧ u=T c

def Vacio (n k j : Nat) := n<k ∧ iterar j (27*n+20)=27*k+20 ∧
  ∀ i, 0<i → i<j → iterar i (27*n+20)%27≠20

theorem numeros (u₁ : 2*a=27*n+20) (u₂ : 2*b=3*a+1)
    (u₃ : 2*c=b) (u₄ : 2*u=c) :
    16*u=81*n+62 ∧ u%27=14 ∧ a%27≠20 ∧ b%27≠20 ∧ c%27≠20 := by
  have lin : 16*u=81*n+62 := by
    calc
      _ = 2*(2*(2*(2*u))) := by omega
      _ = 2*(3*a+1) := by rw [u₄,u₃,u₂]
      _ = 3*(2*a)+2 := by omega
      _ = _ := by rw [u₁]; omega
  obtain ⟨j,rfl⟩ : ∃ j, n=16*j+2 := by
    clear u₁ u₂ u₃ u₄
    exact ⟨u-5*n-4,by omega⟩
  refine ⟨lin,?_,?_,?_,?_⟩
  · clear u₁ u₂ u₃ u₄; omega
  · clear u₂ u₃ u₄ lin; omega
  · clear u₃ u₄ lin; omega
  clear u₁ u₂ u₃
  omega

theorem rango (j : Nat) (v : 0<j) (w : j≤4) : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega

theorem cuatro (p : Inicio n u) :
    16*u=81*n+62 ∧ u%27=14 ∧ iterar 4 (27*n+20)=u ∧
    ∀ i, 0<i → i≤4 → iterar i (27*n+20)%27≠20 := by
  obtain ⟨a,b,c,m,e,g,h,d,q,o,l⟩ := p
  have u₁ : 2*a=27*n+20 := by rw [e,T]; split <;> omega
  have u₂ : 2*b=3*a+1 := by rw [h,T]; split <;> omega
  have u₃ : 2*c=b := by rw [q,T]; split <;> omega
  have u₄ : 2*u=c := by rw [l,T]; split <;> omega
  have v₁ : iterar 1 (27*n+20)=a := e.symm
  have v₂ : iterar 2 (27*n+20)=b := by rw [h,e]; rfl
  have v₃ : iterar 3 (27*n+20)=c := by rw [q,h,e]; rfl
  have v₄ : iterar 4 (27*n+20)=u := by rw [l,q,h,e]; rfl
  obtain ⟨lin,r₄,r₁,r₂,r₃⟩ := numeros u₁ u₂ u₃ u₄
  refine ⟨lin,r₄,v₄,?_⟩
  intro i v w
  rcases rango i v w with rfl|rfl|rfl|rfl
  · rwa [v₁]
  · rwa [v₂]
  · rwa [v₃]
  rw [v₄,r₄]; decide

theorem ultimo (p : Inicio n u) (b : 8≤r) (g : Racha u r) (e : iterar r u%4=0) :
    ∃ k, iterar r u=4*(27*k+20) ∧ n<k := by
  obtain ⟨a,c,_,_⟩ := cuatro p
  have q : iterar r u%27=26 := by
    have t := resto g (Or.inl c) (show r-2≤r by omega)
    have d := g (r-2) (by omega)
    have s := g (r-2+1) (by omega)
    rw [sumar (r-2) 1] at s
    change T (iterar (r-2) u)%2=1 at s
    have o : iterar r u=T (T (iterar (r-2) u)) := by
      conv => lhs; rw [show r=r-2+2 by omega,sumar]
      rfl
    rw [o]
    have w : 2*T (iterar (r-2) u)=3*iterar (r-2) u+1 := by unfold T; split <;> omega
    have z : 2*T (T (iterar (r-2) u))=3*T (iterar (r-2) u)+1 := by rw [T]; split <;> omega
    omega
  have := acotar g b
  exact ⟨iterar r u/108,by omega,by omega⟩

theorem salto (p : Inicio n u) (b : 8≤r) (g : Racha u r) (e : iterar r u%4=0) :
    ∃ k l, Vacio n k (4+r+2) ∧ l<n ∧ Fuente k (18*l+13) := by
  obtain ⟨a,c,d,o⟩ := cuatro p
  obtain ⟨k,f,v⟩ := ultimo p b g e
  have q : u%2=1 := g 0 (by omega)
  obtain ⟨l,w,h⟩ : ∃ l, u=54*l+41 ∧ l<n := ⟨u/54,by omega,by omega⟩
  refine ⟨k,l,⟨v,?_,?_⟩,h,fuente g b w f⟩
  · rw [sumar (4+r) 2,sumar 4 r,d,f]
    change T (T (4*(27*k+20)))=_
    unfold T; repeat' first | omega | split
  intro i x y
  by_cases z : i≤4
  · exact o i x z
  rw [show i=4+(i-4) by omega,sumar 4,d]
  by_cases j : i-4≤r
  · have := resto g (Or.inl c) j
    omega
  rw [show i-4=r+1 by omega,sumar r 1,f]
  change T (4*(27*k+20))%27≠20
  unfold T; split <;> omega

theorem separada (p : Inicio n u) (b : 8≤r) (g : Racha u r) (e : iterar r u%4=0) :
    ∃ k, Vacio n k (4+r+2) ∧ ∀ s t, Fuente n s → Fuente k t → ¬Par s t := by
  obtain ⟨k,l,w,q,h⟩ := salto p b g e
  refine ⟨k,w,?_⟩
  intro s t a f
  rw [unica f h]
  rintro ⟨j,v,d⟩
  rw [← FuenteTerminal.indice a v] at d
  exact IntercalarPrecio.previo q d

end BloqueOculto
#print axioms BloqueOculto.cuatro
#print axioms BloqueOculto.ultimo
#print axioms BloqueOculto.salto
#print axioms BloqueOculto.separada
