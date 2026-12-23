import CodexBCambioDeBase

/- Codex B · Recuento de los dos conjuntos de viajeros en
   cualquier número de vueltas completas de sus respectivos
   períodos. Se reunieron las cinco clases de origen. -/
namespace CodexBCuentaAmbosSentidos
open CodexBArranque CodexBFilasPorClase CodexBDosRestosDeFila
open CodexBCubiertasDeFila CodexBCambioDeBase CodexBRecurrenciaDeUves
open CodexBCincoCopias (Valida)
open CodexBCuentaEnUnaVuelta (conjunto)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
  filas
variable {i j r n k x y : ℕ}

def indices : List ℕ := [0,1,3,6,7]

theorem lista : i∈indices ↔ Valida i := by simp [indices,Valida]

theorem en_clase (h : viaje i n x y) : Valida i := by
  obtain ⟨r,p,rfl,_⟩ := h
  exact CodexBProyectaEntradas.valida p.1

def va (n i x : ℕ) := ∃ y, viaje i n x y
def viene (n i y : ℕ) := ∃ x, viaje i n x y
def parte (n x : ℕ) := ∃ i y, viaje i n x y
def recibe (n y : ℕ) := ∃ i x, viaje i n x y

theorem por_inicio (n i : ℕ) :
    va n i=fun x=>∃ m∈filas toda n i, sale m x := by
  funext x;apply propext
  simp only [va,lectura,sale]
  exact ⟨fun ⟨y,m,h,e⟩=>⟨m,h,y,e⟩,fun ⟨m,h,y,e⟩=>⟨y,m,h,e⟩⟩

theorem por_fin (n i : ℕ) :
    viene n i=fun y=>∃ m∈filas toda n i, llega m y := by
  funext y;apply propext
  simp only [viene,lectura,llega]
  exact ⟨fun ⟨x,m,h,e⟩=>⟨m,h,x,e⟩,fun ⟨m,h,x,e⟩=>⟨x,m,h,e⟩⟩

theorem cinco (F : ℕ → ℕ → Prop) (b : ℕ) (u : ℕ → Prop)
    (e : u=fun x=>∃ i∈indices, F i x)
    (g : ∀ i j x, F i x → F j x → i=j)
    (h : ∀ i, Valida i → (conjunto (F i) b).card=(conjunto (F 0) b).card) :
    (conjunto u b).card=5*(conjunto (F 0) b).card := by
  rw [e,CodexBCuentaEnUnaVuelta.union F b indices (by decide)
    (fun i _ j _=>g i j)]
  have l : indices.map (fun i=>(conjunto (F i) b).card)=
      indices.map (fun _=>(conjunto (F 0) b).card) :=
    List.map_congr_left (fun i p=>h i (lista.mp p))
  rw [l,List.map_const',List.sum_replicate,smul_eq_mul]
  rfl

theorem inicial (p : Valida i) (n k : ℕ) :
    (conjunto (va n i) (binario n k)).card=secuencia 1 n*1360*k := by
  rw [por_inicio,←inicios,ida,cuenta p]

theorem final (p : Valida i) (n k : ℕ) :
    ((conjunto (viene n i) (ternario n k)).card:ℚ)=
      secuencia (1/3:ℚ) n*1360*(3^(altura n-9*n)*k) := by
  rw [por_fin,←finales,vuelta,arb _ p]

theorem salida (n k : ℕ) : (conjunto (parte n) (binario n k)).card=6800*secuencia 1 n*k := by
  have e : parte n=fun x=>∃ i∈indices, va n i x := by
    funext x;apply propext
    exact ⟨fun ⟨i,y,h⟩=>⟨i,lista.mpr (en_clase h),y,h⟩,fun ⟨i,_,g⟩=>⟨i,g⟩⟩
  have g (i j x : ℕ) (p : va n i x) (q : va n j x) : i=j := by
    rw [por_inicio] at p q
    obtain ⟨m,u,v⟩ := p
    obtain ⟨b,f,h⟩ := q
    exact (unica_ida u f v h).1
  rw [cinco _ _ _ e g (fun _ p=>(inicial p _ _).trans (inicial (by decide) _ _).symm),
    inicial (by decide)]
  ring

theorem llegada (n k : ℕ) : ((conjunto (recibe n) (ternario n k)).card:ℚ)=
    6800*secuencia (1/3:ℚ) n*3^(altura n-9*n)*k := by
  have e : recibe n=fun y=>∃ i∈indices, viene n i y := by
    funext y;apply propext
    exact ⟨fun ⟨i,x,h⟩=>⟨i,lista.mpr (en_clase h),x,h⟩,fun ⟨i,_,g⟩=>⟨i,g⟩⟩
  have g (i j y : ℕ) (p : viene n i y) (q : viene n j y) : i=j := by
    rw [por_fin] at p q
    obtain ⟨m,u,v⟩ := p
    obtain ⟨b,f,h⟩ := q
    exact (unica_vuelta u f v h).1
  have h (i : ℕ) (p : Valida i) : (conjunto (viene n i) (ternario n k)).card=
      (conjunto (viene n 0) (ternario n k)).card := by
    exact_mod_cast (final p n k).trans (final (i:=0) (by decide) n k).symm
  rw [cinco _ _ _ e g h,Nat.cast_mul,Nat.cast_ofNat,final (by decide)]
  ring

end CodexBCuentaAmbosSentidos
#print axioms CodexBCuentaAmbosSentidos.inicial
#print axioms CodexBCuentaAmbosSentidos.final
#print axioms CodexBCuentaAmbosSentidos.salida
#print axioms CodexBCuentaAmbosSentidos.llegada
